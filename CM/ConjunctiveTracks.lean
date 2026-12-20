import CM.Conjunctive
import CM.Surface.Annotation

namespace CM.CIG

variable {N F T : Type}
def casesOn (alphabet : List T) (f : T → Expr N F T) : Expr N F T :=
  alphabet.foldr (fun a e => .alt (.read a (f a)) e) .fail

@[simp] theorem fail (g : Grammar N F T) (s w) : ¬ Derives g .fail s w := fun h => by cases h

@[simp] theorem cases_nil (g : Grammar N F T) (as : List T) (f : T → Expr N F T) (s) :
    ¬ Derives g (casesOn as f) s [] := by
  induction as <;> simp_all [casesOn]

theorem cases_cons (g : Grammar N F T) (as : List T) (f : T → Expr N F T) (s a w) :
    Derives g (casesOn as f) s (a::w) ↔ a ∈ as ∧ Derives g (f a) s w := by
  induction as with
  | nil => simp [casesOn]
  | cons b bs ih =>
    change Derives g (.alt (.read b (f b)) (casesOn bs f)) _ _ ↔ _
    by_cases e : b = a
    · subst b; simp [ih]
    · simp [ih,e,Ne.symm e]

namespace Tracks
open Surface
inductive Name where
  | start | tree | free | busy
abbrev Rule := Expr Name (Option Kind) Letter

def treeStep (a : Letter) : Rule :=
  match event a with
  | none => .call .tree
  | some (true,k) => .push (some k) (.call .tree)
  | some (false,k) => .pop (some k) (.call .tree)

def defStep (b : Bool) (a : Letter) : Rule :=
  match binding a with
  | none => .call (if b then .busy else .free)
  | some bit => if bit == b then .fail else .call (if bit then .busy else .free)

/-- Finite literal expansion is only used in the specification. -/
noncomputable def grammar : Grammar Name (Option Kind) Letter where
  names := [.start,.tree,.free,.busy]
  complete := by intro n; cases n <;> simp
  start := .start
  rhs
    | .start => .both (.push none (.call .tree)) (.call .free)
    | .tree => .alt (.pop none .eps) (casesOn alphabet treeStep)
    | .free => .alt .eps (casesOn alphabet (defStep false))
    | .busy => .alt .fail (casesOn alphabet (defStep true))

def matchTree : List Kind → List Edge → Bool
  | s, [] => s.isEmpty
  | s, (true,k)::es => matchTree (k::s) es
  | [], (false,_)::_ => false
  | h::s, (false,k)::es => if k = h then matchTree s es else false

def matchDefs : Bool → List Bool → Bool
  | b, [] => !b
  | b, a::w => if a == b then false else matchDefs a w

def accept (w : Word) := matchTree [] (events w) && matchDefs false (bindings w)

def flags (s : List Kind) := s.map some ++ [none]

theorem tree_iff (w : Word) (s : List Kind) :
    Derives grammar (.call .tree) (flags s) w ↔ matchTree s (events w) = true := by
  induction w generalizing s with
  | nil =>
    rw [unfold_call]
    change Derives grammar (.alt (.pop none .eps) (casesOn alphabet treeStep)) _ _ ↔ _
    cases s <;> simp [flags,events,matchTree]
  | cons a w ih =>
    rw [unfold_call]
    change Derives grammar (.alt (.pop none .eps) (casesOn alphabet treeStep)) _ _ ↔ _
    have no : ¬ Derives grammar (.pop none .eps) (flags s) (a::w) := by
      cases s <;> simp [flags]
    rw [alt,cases_cons,or_iff_right no,and_iff_right (mem_alphabet a)]
    have step (k : Kind) (t : List Kind) : flags (k::t) = some k :: flags t := rfl
    change Derives grammar (treeStep a) _ _ ↔
      matchTree s (List.filterMap event (a::w)) = true
    rw [List.filterMap_cons]
    unfold treeStep
    cases event a with
    | none => exact ih s
    | some e =>
      rcases e with ⟨_|_,k⟩
      · cases s with
        | nil => simp [flags,matchTree]
        | cons h t => by_cases eq : k = h <;> simp [step,matchTree,eq,ih,events] <;> apply ih
      · rw [push,← step]; simp only [matchTree]; exact ih (k::s)

theorem defs_iff (w : Word) (b : Bool) :
    Derives grammar (.call (if b then .busy else .free)) [] w ↔
      matchDefs b (bindings w) = true := by
  induction w generalizing b with
  | nil =>
    cases b <;> rw [unfold_call] <;> simp [grammar,bindings,matchDefs]
  | cons a w ih =>
    have eq (d : Bool) :
        Derives grammar (.call (if d then .busy else .free)) [] (a::w) ↔
          Derives grammar (defStep d a) [] w := by
      cases d
      · rw [unfold_call]
        change Derives grammar (.alt .eps (casesOn alphabet (defStep false))) [] _ ↔ _
        simp [cases_cons,mem_alphabet]
      · have e : (if true = true then Name.busy else Name.free) = Name.busy := rfl
        rw [e,unfold_call]
        change Derives grammar (.alt .fail (casesOn alphabet (defStep true))) [] _ ↔ _
        simp [cases_cons,mem_alphabet]
    rw [eq]
    unfold defStep bindings
    rw [List.filterMap_cons]
    cases binding a with
    | none => exact ih b
    | some d =>
      by_cases h : (d == b) = true
      · simp [h,matchDefs]
      · simp [h,matchDefs]; exact ih d

theorem generates_iff (w : Word) : grammar.Generates w ↔ accept w = true := by
  rw [Grammar.Generates,unfold_call]
  change Derives grammar (.both (.push none (.call .tree)) (.call .free)) [] w ↔ _
  rw [both,push,accept,Bool.and_eq_true]
  exact and_congr (tree_iff w []) (defs_iff w false)

def Balanced (es : List Edge) : Prop := ∀ s t, matchTree s (es ++ t) = matchTree s t

theorem unit : Balanced [] := fun _ _ => rfl
theorem join {x y} (a : Balanced x) (b : Balanced y) : Balanced (x ++ y) := by
  intro s t; rw [List.append_assoc,a,b]
theorem wrap (k : Kind) {es} (h : Balanced es) : Balanced (surround k es) := by
  intro s t
  simp only [surround,List.cons_append,List.append_assoc,matchTree]
  rw [h]; simp [matchTree]

mutual
  theorem node (x : Surface.Inline) : Balanced (leaf x) := by
    cases x <;> simp only [leaf] <;> apply wrap <;> first | exact unit | apply nodes
  theorem nodes (xs : List Surface.Inline) : Balanced (leaves xs) := by
    cases xs with
    | nil => exact unit
    | cons x xs => exact join (node x) (nodes xs)
end

mutual
  theorem block (x : Surface.Tree) : Balanced (branch x) := by
    cases x <;> simp only [branch] <;> apply wrap <;>
      first | exact unit | apply nodes | apply blocks | apply rows
  theorem blocks (xs : List Surface.Tree) : Balanced (outline xs) := by
    cases xs with
    | nil => exact unit
    | cons x xs => exact join (block x) (blocks xs)
  theorem rows (xs : List (List Surface.Tree)) : Balanced (items xs) := by
    cases xs with
    | nil => exact unit
    | cons x xs => exact join (wrap .item (blocks x)) (rows xs)
end

theorem necessary (w : Word) (h : language w) : grammar.Generates w := by
  obtain ⟨xs,rfl⟩ := h
  rw [generates_iff,accept,events_annotate,bindings_annotate,Bool.and_eq_true]
  constructor
  · simpa using blocks (Surface.parse (String.mk xs)).trees [] []
  · unfold defTrack
    generalize (Surface.parse (String.mk xs)).definitions = ds
    induction ds with
    | nil => rfl
    | cons d ds ih => exact ih

/-- Empty source with a spurious definition. Both projections are well formed,
but no parser could produce a definition from the empty string. -/
def spurious : Word := [.inr (.inl true), .inr (.inl false)]

theorem strict : grammar.Generates spurious ∧ ¬ language spurious := by
  refine ⟨(generates_iff _).mpr rfl, ?_⟩
  rintro ⟨xs,h⟩
  have e := (congrArg source h).trans (source_annotate xs)
  change [] = xs at e
  subst xs
  have b := (congrArg bindings h).trans (bindings_annotate [])
  have nil : defTrack (Surface.parse (String.mk [])) = [] := by rfl
  rw [nil] at b
  contradiction

end Tracks
end CM.CIG
