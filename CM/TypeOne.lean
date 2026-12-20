import Std

/-!
## Noncontracting grammars and a CommonMark graph language

This module is independent of the executable attribute grammar.  There are no
predicates on rewrite steps beyond membership in a finite table.  The example
relates the **source and rendering together**, for documents consisting of a
single code span with a nonempty body over `a`, `b`.  The body has unbounded
length.  In particular, this is not an argument about the language of valid
source strings or about the complexity of reference labels.
-/

namespace CM.TypeOne

abbrev Form (N T : Type) := List (N ⊕ T)
abbrev Production (N T : Type) := Form N T × Form N T

/-- A finite list of noncontracting productions, each rewriting at least
one nonterminal. The concrete instance below uses finite alphabets. -/
structure Grammar (N T : Type) where
  start : N
  rules : List (Production N T)
  checked : rules.all (fun r => r.1.any Sum.isLeft && r.1.length ≤ r.2.length) = true

namespace Grammar
variable {N T : Type} (g : Grammar N T)

inductive Step : Form N T → Form N T → Prop where
  | replace (p q : Form N T) {l r : Form N T} (mem : (l, r) ∈ g.rules) :
      Step (p ++ l ++ q) (p ++ r ++ q)

inductive Steps (a : Form N T) : Form N T → Prop where
  | refl : Steps a a
  | snoc {b c} : Steps a b → g.Step b c → Steps a c

def Generates (w : List T) : Prop := g.Steps [.inl g.start] (w.map Sum.inr)

theorem length_mono {a b : Form N T} (h : g.Steps a b) : a.length ≤ b.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | snoc _ h ih =>
    apply Nat.le_trans ih
    cases h with
    | replace p q mem =>
      have h := List.all_eq_true.mp g.checked _ mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_append]
      exact Nat.add_le_add_right (Nat.add_le_add_left h.2 _) _

theorem chain {a b c : Form N T} (h : g.Steps a b) (k : g.Steps b c) : g.Steps a c := by
  induction k with
  | refl => exact h
  | snoc _ step ih => exact .snoc ih step

theorem surround (p q : Form N T) {a b} (h : g.Steps a b) :
    g.Steps (p ++ a ++ q) (p ++ b ++ q) := by
  induction h with
  | refl => exact .refl
  | snoc _ h ih =>
    refine .snoc ih ?_
    cases h with
    | replace s t mem =>
      simpa only [List.append_assoc] using Step.replace (g := g) (p ++ s) (t ++ q) mem

end Grammar

inductive Var where
  | start | seed | move (b : Bool) | pivot
  deriving DecidableEq, Repr

/-- Three fixed tokens are expanded into character sequences by `serialize`.
The seam includes a delimiter outside Unicode. -/
inductive Token where
  | opening | bit (b : Bool) | seam | closing
  deriving DecidableEq, Repr

def letter (b : Bool) : Char := if b then 'b' else 'a'

def expand : Token → List (Option Char)
  | .opening => [some '`']
  | .bit b => [some (letter b)]
  | .seam => [some '`', none] ++ "<p><code>".toList.map some
  | .closing => "</code></p>\n".toList.map some

def serialize (w : List Token) : List (Option Char) := w.flatMap expand

def graph (w : List Bool) : List Token :=
  [.opening] ++ w.map .bit ++ [.seam] ++ w.map .bit ++ [.closing]

theorem serialized_graph (w : List Bool) :
    serialize (graph w) =
      (['`'] ++ w.map letter ++ ['`']).map some ++ [none] ++
      ("<p><code>".toList ++ w.map letter ++ "</code></p>\n".toList).map some := by
  have h : (w.map Token.bit).flatMap expand = (w.map letter).map some := by
    induction w with
    | nil => rfl
    | cons x xs ih => simp [expand, ih]
  simp [serialize, graph, h, expand, List.append_assoc]

abbrev Sym := Var ⊕ Token
abbrev Word := Form Var Token
abbrev Prod := Production Var Token

private def S : Sym := .inl .start
private def I : Sym := .inl .seed
private def M (b : Bool) : Sym := .inl (.move b)
private def E : Sym := .inl .pivot
private def O : Sym := .inr .opening
private def X (b : Bool) : Sym := .inr (.bit b)
private def D : Sym := .inr .seam
private def Z : Sym := .inr .closing

private def initRule (b : Bool) : Prod := ([S], [I, X b, M b, E, Z])
private def pushRule (b : Bool) : Prod := ([I], [I, X b, M b])
private def crossRule (x y : Bool) : Prod := ([M x, X y], [X y, M x])
private def exitRule (b : Bool) : Prod := ([M b, E], [E, X b])

/-- Full table of 12 productions. New pairs are prepended by the seed.
A moving bit may cross source letters but may never cross another moving bit.
The pivot converts the moving bits into output, preserving their order. -/
def codeGrammar : Grammar Var Token where
  start := .start
  rules := [initRule false, initRule true, pushRule false, pushRule true,
            crossRule false false, crossRule false true,
            crossRule true false, crossRule true true,
            exitRule false, exitRule true, ([I], [O]), ([E], [D])]
  checked := by decide

private theorem init_mem (x : Bool) : initRule x ∈ codeGrammar.rules := by
  cases x <;> simp [codeGrammar]
private theorem push_mem (x : Bool) : pushRule x ∈ codeGrammar.rules := by
  cases x <;> simp [codeGrammar]
private theorem cross_mem (x y : Bool) : crossRule x y ∈ codeGrammar.rules := by
  cases x <;> cases y <;> simp [codeGrammar]
private theorem exit_mem (x : Bool) : exitRule x ∈ codeGrammar.rules := by
  cases x <;> simp [codeGrammar]

private theorem one (p q : Word) (r : Prod) (mem : r ∈ codeGrammar.rules) :
    codeGrammar.Steps (p ++ r.1 ++ q) (p ++ r.2 ++ q) :=
  .snoc .refl (.replace p q mem)

/-- A moving bit can reach the pivot through any finite sequence of letters. -/
private theorem move_all (x : Bool) (w : List Bool) :
    codeGrammar.Steps (M x :: w.map X ++ [E]) (w.map X ++ [E, X x]) := by
  induction w with
  | nil => exact one [] [] _ (exit_mem x)
  | cons y ys ih =>
    have h := one [] (ys.map X ++ [E]) _ (cross_mem x y)
    exact codeGrammar.chain h (codeGrammar.surround [X y] [] ih |>
      fun k => by simpa [crossRule] using k)

private theorem generate_pair (w : List Bool) (hn : w ≠ []) :
    codeGrammar.Steps [S] ([I] ++ w.map X ++ [E] ++ w.map X ++ [Z]) := by
  induction w with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact codeGrammar.chain (one [] [] _ (init_mem x)) (one [I, X x] [Z] _ (exit_mem x))
    · have h₁ := codeGrammar.chain (ih h)
        (one [] (xs.map X ++ [E] ++ xs.map X ++ [Z]) _ (push_mem x))
      have h₂ := codeGrammar.surround [I, X x] (xs.map X ++ [Z]) (move_all x xs)
      simp only [pushRule, List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂
      simpa only [List.map_cons, List.cons_append, List.nil_append, List.append_assoc] using
        codeGrammar.chain h₁ h₂

/-- Completeness of the table on the specified infinite family. -/
theorem code_complete (w : List Bool) (hn : w ≠ []) : codeGrammar.Generates (graph w) := by
  have h₁ := codeGrammar.chain (generate_pair w hn)
    (one [] (w.map X ++ [E] ++ w.map X ++ [Z]) ([I], [O]) (by simp [codeGrammar]))
  have h₂ := one ([O] ++ w.map X) (w.map X ++ [Z]) ([E], [D]) (by simp [codeGrammar])
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂
  simpa [Grammar.Generates, graph, S, O, X, D, Z, codeGrammar, List.append_assoc,
    Function.comp_def] using codeGrammar.chain h₁ h₂

/- Soundness. Read two ordered projections of an intermediate word. Before the
pivot, terminal letters belong to the source and moving letters to the output.
After the pivot, only terminal letters and the closing token are allowed. -/

private inductive Phase where
  | source | output | done

private abbrev Pair := List Bool × List Bool

private def leftBit (x : Bool) (p : Pair) : Pair := (x :: p.1, p.2)
private def rightBit (x : Bool) (p : Pair) : Pair := (p.1, x :: p.2)

private def scan : Phase → Word → Option Pair
  | .source, .inr (.bit b) :: w => (scan .source w).map (leftBit b)
  | .source, .inl (.move b) :: w => (scan .source w).map (rightBit b)
  | .source, .inl .pivot :: w => scan .output w
  | .source, .inr .seam :: w => scan .output w
  | .output, .inr (.bit b) :: w => (scan .output w).map (rightBit b)
  | .output, .inr .closing :: w => scan .done w
  | .done, [] => some ([], [])
  | _, _ => none

private def balanced : Word → Prop
  | [.inl .start] => True
  | .inl .seed :: w | .inr .opening :: w =>
    ∃ bits : List Bool, bits ≠ [] ∧ scan .source w = some (bits, bits)
  | _ => False

private theorem scan_rule {l r : Word} (mem : (l,r) ∈ codeGrammar.rules) (s : Phase) (q : Word) :
    scan s (l ++ q) = scan s (r ++ q) := by
  simp only [codeGrammar, List.mem_cons, List.not_mem_nil, or_false,
    initRule, pushRule, crossRule, exitRule, Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl, rfl⟩ <;>
    cases s
  all_goals first
    | rfl
    | simp only [List.cons_append, List.nil_append, M, X, scan, Option.map_map,
        Function.comp_def, leftBit, rightBit]

private theorem scan_context {l r : Word} (mem : (l,r) ∈ codeGrammar.rules)
    (p q : Word) (s : Phase) :
    scan s (p ++ l ++ q) = scan s (p ++ r ++ q) := by
  induction p generalizing s with
  | nil => exact scan_rule mem s q
  | cons sym p ih =>
    rcases sym with v|t
    · cases v <;> cases s <;> simp only [List.cons_append, scan, ih]
    · cases t <;> cases s <;> simp only [List.cons_append, scan, ih]

private theorem balance_init (b : Bool) (q : Word) (h : balanced ([S] ++ q)) :
    balanced ([I, X b, M b, E, Z] ++ q) := by
  cases q with
  | nil => exact ⟨[b], by simp, rfl⟩
  | cons => simp [S, balanced] at h

private theorem balance_push (b : Bool) (q : Word) (h : balanced ([I] ++ q)) :
    balanced ([I, X b, M b] ++ q) := by
  obtain ⟨bits, _, ht⟩ := h
  change scan .source q = some (bits, bits) at ht
  exact ⟨b :: bits, by simp, by simp [scan, X, M, ht, leftBit, rightBit]⟩

private theorem balance_rule {l r : Word} (mem : (l,r) ∈ codeGrammar.rules) (q : Word) :
    balanced (l ++ q) → balanced (r ++ q) := by
  simp only [codeGrammar, List.mem_cons, List.not_mem_nil, or_false,
    initRule, pushRule, crossRule, exitRule, Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl, rfl⟩
  · exact balance_init false q
  · exact balance_init true q
  · exact balance_push false q
  · exact balance_push true q
  all_goals simp [balanced, E, M, O, X, D, I]

private theorem balance_step {a b : Word} (h : balanced a) (st : codeGrammar.Step a b) :
    balanced b := by
  cases st with
  | replace p q mem =>
    cases p with
    | nil => exact balance_rule mem q h
    | cons y ys =>
      have e := scan_context mem ys q .source
      rcases y with v|t
      · cases v with
        | seed => simpa only [List.cons_append, balanced, e] using h
        | start =>
          have hl : _ := List.all_eq_true.mp codeGrammar.checked _ mem
          simp only [Bool.and_eq_true] at hl
          have n := hl.1
          rename_i l r
          cases l <;> cases ys <;> simp [balanced] at h n
        | _ => simp [balanced] at h
      · cases t <;> simp only [List.cons_append, balanced, e] at h ⊢ <;> exact h

private theorem map_pair_eq (f : Pair → Pair) (p : Option Pair) (y : Pair) :
    p.map f = some y ↔ ∃ x, p = some x ∧ f x = y := by
  cases p <;> simp

private theorem read_output (ts : List Token) (a b : List Bool)
    (h : scan .output (ts.map Sum.inr) = some (a, b)) :
    a = [] ∧ ts = b.map .bit ++ [.closing] := by
  induction ts generalizing a b with
  | nil => simp [scan] at h
  | cons t ts ih =>
    cases t with
    | opening | seam => simp [scan] at h
    | bit c =>
      simp only [List.map_cons, scan, map_pair_eq] at h
      obtain ⟨⟨u, v⟩, h₁, h₂⟩ := h
      simp [rightBit] at h₂
      rcases h₂ with ⟨rfl, rfl⟩
      obtain ⟨ha, ht⟩ := ih _ _ h₁
      exact ⟨ha, by simp [ht]⟩
    | closing =>
      cases ts <;> simp [scan] at h
      simp [h.1, h.2]

private theorem read_source (ts : List Token) (a b : List Bool)
    (h : scan .source (ts.map Sum.inr) = some (a, b)) :
    ts = a.map .bit ++ [.seam] ++ b.map .bit ++ [.closing] := by
  induction ts generalizing a b with
  | nil => simp [scan] at h
  | cons t ts ih =>
    cases t with
    | opening | closing => simp [scan] at h
    | bit c =>
      simp only [List.map_cons, scan, map_pair_eq] at h
      obtain ⟨⟨u, v⟩, h₁, h₂⟩ := h
      simp [leftBit] at h₂
      rcases h₂ with ⟨rfl, rfl⟩
      simp [ih _ _ h₁]
    | seam =>
      have ⟨ha, ht⟩ := read_output ts a b h
      simp [ha, ht]

/-- Soundness for *all* derivations, including noncanonical rewrite orders. -/
theorem code_sound {ts : List Token} (h : codeGrammar.Generates ts) :
    ∃ w : List Bool, w ≠ [] ∧ ts = graph w := by
  have inv : ∀ {v : Word}, codeGrammar.Steps [S] v → balanced v := by
    intro v hv
    induction hv with
    | refl => exact True.intro
    | snoc _ st ih => exact balance_step ih st
  have hb := inv h
  cases ts with
  | nil => simp [balanced] at hb
  | cons t ts =>
    cases t with
    | opening =>
      obtain ⟨w, hn, hw⟩ := hb
      exact ⟨w, hn, by simp [graph, read_source ts w w hw]⟩
    | _ => simp [balanced] at hb

/-- This is equality of the generated language with a graph, not just an
inclusion or a test on finitely many words. -/
theorem code_iff (ts : List Token) :
    codeGrammar.Generates ts ↔ ∃ w : List Bool, w ≠ [] ∧ ts = graph w := by
  refine ⟨code_sound, ?_⟩
  rintro ⟨w, hn, rfl⟩
  exact code_complete w hn

/-- The exact language after spelling out the tokens as tagged characters. -/
theorem serialized_code_iff (s : List (Option Char)) :
    (∃ ts, codeGrammar.Generates ts ∧ serialize ts = s) ↔
    ∃ w : List Bool, w ≠ [] ∧
      (['`'] ++ w.map letter ++ ['`']).map some ++ [none] ++
      ("<p><code>".toList ++ w.map letter ++ "</code></p>\n".toList).map some = s := by
  constructor
  · rintro ⟨ts, h, rfl⟩
    obtain ⟨w, hn, rfl⟩ := code_sound h
    exact ⟨w, hn, (serialized_graph w).symm⟩
  · rintro ⟨w, hn, rfl⟩
    exact ⟨graph w, code_complete w hn, serialized_graph w⟩

example : codeGrammar.Generates (graph [false, true, true]) :=
  code_complete _ (by decide)

example : ¬ codeGrammar.Generates [.opening, .bit false, .seam, .bit true, .closing] := by
  intro h
  obtain ⟨w, hn, he⟩ := code_sound h
  cases w with
  | nil => contradiction
  | cons b xs =>
    cases b <;> cases xs <;> simp [graph] at he

end CM.TypeOne
