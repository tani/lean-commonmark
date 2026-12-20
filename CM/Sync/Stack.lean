import CM.Sync.Meet
import CM.ConjunctiveMarkdown

/-!
# Two ordinary indexed grammars for the emphasis and bracket obstruction

All recursive references within a grammar are ordinary Aho references.
The two derivations share only their terminal word. In particular the
character-level grammars do not have access to a common tokenization.
-/
namespace CM.Sync.Paragraph
open IG Surface.Machine

inductive State where
  | init | scan | emit (b : Bool) | trash
  deriving DecidableEq, Repr

/-- The stack bottom is `none`. In the first grammar `some b` records
a particular opener. The second uses only `some true`, as a unary count. -/
abbrev Flag := Option Bool
abbrev G := Grammar State Flag Op
abbrev R := IG.Rule State Flag Op

def next (a : Op) (x : State := .scan) : Form State Op :=
  [.inr a,.inl x]

/-- Accept exactly the words with properly nested singleton emphasis roles.
A push rule leaves the terminal emission to an auxiliary state. -/
def eRules : List R := [
    .push .init .scan none,
    .push .scan (.emit false) (some false),
    .push .scan (.emit true) (some true),
    .copy (.emit false) (next (.push false)),
    .copy (.emit true) (next (.push true)),
    .pop .scan (some false) (next (.pop false)),
    .pop .scan (some true) (next (.pop true)),
    .copy .scan (next .inc),
    .copy .scan (next .dec),
    .copy .scan (next .zero),
    .pop .scan none [] ]

/-- Decrement at zero and the zero test inspect the bottom by popping
it and using `init` to restore it. A nonzero final count is allowed. -/
def bRules : List R := [
    .push .init .scan none,
    .push .scan (.emit true) (some true),
    .copy (.emit true) (next .inc),
    .pop .scan (some true) (next .dec),
    .pop .scan none (next .dec .init),
    .pop .scan none (next .zero .init),
    .copy .scan (next (.push false)),
    .copy .scan (next (.push true)),
    .copy .scan (next (.pop false)),
    .copy .scan (next (.pop true)),
    .copy .scan [] ]

def emphasis : G := ⟨.init,eRules⟩
def brackets : G := ⟨.init,bRules⟩

private theorem e_rules : emphasis.rules = eRules := rfl
private theorem b_rules : brackets.rules = bRules := rfl

def head : R → State
  | .copy x _ | .push x .. | .pop x .. => x

def step (g : G) (s : List Flag) (w : List Op) : R → Prop
  | .copy _ rhs => g.Expands s rhs w
  | .push _ y f => g.Derives y (f::s) w
  | .pop _ f rhs => match s with
    | [] => False
    | h::t => h = f ∧ g.Expands t rhs w

theorem via (g : G) (x : State) (s : List Flag) (w : List Op) :
    g.Derives x s w ↔ ∃ r ∈ g.rules, head r = x ∧ step g s w r := by
  constructor
  · intro h
    cases h with
    | copy m d | push m d => exact ⟨_,m,rfl,d⟩
    | pop m d => exact ⟨_,m,rfl,rfl,d⟩
  · rintro ⟨r,m,rfl,d⟩
    cases r with
    | copy => exact .copy m d
    | push => exact .push m d
    | pop =>
      cases s with
      | nil => exact False.elim d
      | cons =>
        obtain ⟨rfl,d⟩ := d
        exact .pop m d

theorem empty (g : G) (s w) : g.Expands s [] w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem letter (g : G) (s w a x) :
    g.Expands s (next a x) w ↔ ∃ u, w = a :: u ∧ g.Derives x s u := by
  constructor
  · intro h
    cases h with
    | terminal d =>
      cases d with
      | child e r =>
        cases r
        exact ⟨_, by simp,e⟩
  · rintro ⟨u,rfl,h⟩
    exact .terminal (by simpa using Grammar.Expands.child h .nil)

private theorem em_emit (b : Bool) (s w) :
    emphasis.Derives (.emit b) s w ↔
      ∃ u, w = .push b :: u ∧ emphasis.Derives .scan s u := by
  rw [via]
  cases b <;> simp [e_rules,eRules,head,step,letter]

private theorem inc_emit (s w) :
    brackets.Derives (.emit true) s w ↔
      ∃ u, w = .inc :: u ∧ brackets.Derives .scan s u := by
  rw [via]
  simp [b_rules,bRules,head,step,letter]

private theorem br_start (s w) :
    brackets.Derives .init s w ↔ brackets.Derives .scan (none :: s) w := by
  rw [via]
  simp [b_rules,bRules,head,step]

def stack (s : List Bool) := s.map some ++ [none]
def count (n : Nat) : List Flag := List.replicate n (some true) ++ [none]

private theorem em_scan (s : List Bool) (w : List Op) :
    emphasis.Derives .scan (stack s) w ↔ runStack s w = some [] := by
  induction w generalizing s with
  | nil =>
    rw [via]
    cases s <;> simp [e_rules,eRules,head,step,stack,runStack,letter,empty,em_emit]
  | cons a w ih =>
    rw [via]
    cases a <;> try (rename_i b; cases b)
    all_goals cases s with
      | nil =>
        simp [e_rules,eRules,head,step,stack,em_emit,letter,empty,runStack]
        all_goals rw [← ih]; rfl
      | cons d t =>
        cases d <;> simp [e_rules,eRules,head,step,stack,em_emit,letter,empty,runStack]
        all_goals rw [← ih]; rfl

private theorem br_scan (n : Nat) (w : List Op) :
    brackets.Derives .scan (count n) w ↔ (runCounter n w).isSome = true := by
  induction w generalizing n with
  | nil =>
    rw [via]
    simp [b_rules,bRules,head,step,runCounter,empty]
  | cons a w ih =>
    rw [via]
    have succ (k : Nat) : count (k+1) = some true :: count k := by
      simp [count,List.replicate_succ]
    have nil : count 0 = [none] := rfl
    cases a <;> try (rename_i b; cases b)
    all_goals cases n <;>
      simp [b_rules,bRules,head,step,succ,nil,inc_emit,letter,empty,runCounter,br_start]
    all_goals first | apply ih | rw [← ih]; simp [succ,nil]

theorem emphasis_iff (w : List Op) :
    emphasis.Generates w ↔ runStack [] w = some [] := by
  change emphasis.Derives .init [] w ↔ _
  rw [via]
  simp [e_rules,eRules,head,step]
  exact em_scan [] w

theorem brackets_iff (w : List Op) :
    brackets.Generates w ↔ (runCounter 0 w).isSome = true := by
  change brackets.Derives .init [] w ↔ _
  rw [br_start]
  exact br_scan 0 w

theorem op_iff (w : List Op) :
    Valid w ↔ emphasis.Generates w ∧ brackets.Generates w :=
  and_congr (emphasis_iff w).symm (brackets_iff w).symm

theorem op_meet : FiniteMeet Valid :=
  FiniteMeet.two (Indexed.base emphasis) (Indexed.base brackets) op_iff

theorem op_separation : FiniteMeet Valid ∧ ¬ Indexed Valid :=
  ⟨op_meet, valid_not_indexed⟩

/-- Expand the seven literal chunks plus the fixed initial and final characters. -/
def raw (g : G) := Frame.grammar (Hom.compile g token) ['\\','.'] ['z']

theorem raw_iff (g : G) (xs : Chars) :
    (raw g).Generates xs ↔ ∃ w, g.Generates w ∧ xs = program w := by
  rw [raw,Frame.generates_iff]
  simp only [Hom.compile_iff,program]
  constructor
  · rintro ⟨_,⟨w,d,rfl⟩,rfl⟩
    exact ⟨w,d,rfl⟩
  · rintro ⟨w,d,rfl⟩
    exact ⟨_,⟨w,d,rfl⟩,rfl⟩

theorem program_injective (u v : List Op) (e : program u = program v) : u = v := by
  simp only [program,List.append_cancel_right_eq,List.append_cancel_left_eq] at e
  exact CIG.Paragraph.injective u v e

/-- Two literal 12-rule Aho grammars. Their derivations need not share
anything except the output string, since the code is uniquely decodable. -/
theorem raw_rules : (raw emphasis).rules.length = 12 ∧ (raw brackets).rules.length = 12 :=
  ⟨rfl,rfl⟩

theorem raw_intersection (xs : Chars) :
    CIG.Paragraph.markdown.Generates xs ↔
    (raw emphasis).Generates xs ∧ (raw brackets).Generates xs := by
  rw [CIG.Paragraph.raw_iff,raw_iff,raw_iff]
  constructor
  · rintro ⟨w,d,rfl⟩
    obtain ⟨a,b⟩ := (op_iff _).mp d
    exact ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩⟩
  · rintro ⟨⟨u,a,rfl⟩,⟨v,b,e⟩⟩
    obtain rfl := program_injective _ _ e
    exact ⟨_,(op_iff u).mpr ⟨a,b⟩,rfl⟩

theorem raw_meet : FiniteMeet CIG.Paragraph.markdown.Generates :=
  FiniteMeet.two (Indexed.base _) (Indexed.base _) raw_intersection

def query (xs : Chars) : Prop :=
  CIG.Paragraph.family xs ∧ plain (CM.parse (String.mk xs)) = true

theorem parser_iff (xs : Chars) : query xs ↔
    (raw emphasis).Generates xs ∧ (raw brackets).Generates xs :=
  (CIG.Paragraph.markdown_iff xs).symm.trans (raw_intersection xs)

theorem raw_separation : FiniteMeet query ∧ ¬ Indexed query := by
  have eq : CIG.Paragraph.markdown.Generates = query :=
    funext fun xs => propext (CIG.Paragraph.markdown_iff xs)
  rw [← eq]
  exact ⟨raw_meet,CIG.Paragraph.source_separation.2⟩

/-- A constant Boolean track records success or failure on every input
of the paragraph family, including all the failures. -/
def graph (w : List (Char × Bool)) : Prop :=
  ∃ ops b, (b = true ↔ Valid ops) ∧ w = (program ops).map (fun c => (c,b))

end CM.Sync.Paragraph
