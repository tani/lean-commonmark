import CM.Indexed

/-! Finite conjunctive indexed grammars. Each internal expression can be
named by a fresh nonterminal. No rule has access to Lean predicates or
transformations on a string. Both branches see the same input and stack. -/
namespace CM.CIG

inductive Expr (N F T : Type) where
  | fail | eps
  | call (x : N)
  | read (a : T) (body : Expr N F T)
  | cat (p q : Expr N F T)
  | alt (p q : Expr N F T)
  | both (p q : Expr N F T)
  | push (f : F) (p : Expr N F T)
  | pop (f : F) (p : Expr N F T)
  deriving Repr

structure Grammar (N F T : Type) where
  names : List N
  complete : ∀ x, x ∈ names
  start : N
  rhs : N → Expr N F T

variable {N F T : Type} (g : Grammar N F T)

inductive Derives : Expr N F T → List F → List T → Prop where
  | eps : Derives .eps s []
  | call : Derives (g.rhs x) s w → Derives (.call x) s w
  | read : Derives p s w → Derives (.read a p) s (a :: w)
  | cat : Derives p s u → Derives q s v → Derives (.cat p q) s (u ++ v)
  | left : Derives p s w → Derives (.alt p q) s w
  | right : Derives q s w → Derives (.alt p q) s w
  | both : Derives p s w → Derives q s w → Derives (.both p q) s w
  | push : Derives p (f :: s) w → Derives (.push f p) s w
  | pop : Derives p s w → Derives (.pop f p) (f :: s) w

def Grammar.Generates (w : List T) := Derives g (.call g.start) [] w

def Conjunctive (L : List T → Prop) : Prop :=
  ∃ (A B : Type) (h : Grammar A B T), ∀ w, h.Generates w ↔ L w

variable {s : List F} {w : List T} {p q : Expr N F T} {x : N} {a b : T} {f k : F}

theorem unfold_call : Derives g (.call x) s w ↔ Derives g (g.rhs x) s w :=
  ⟨fun h => by cases h; assumption, .call⟩

@[simp] theorem both : Derives g (.both p q) s w ↔ Derives g p s w ∧ Derives g q s w :=
  ⟨fun h => by cases h; constructor <;> assumption,fun h => .both h.1 h.2⟩

@[simp] theorem alt : Derives g (.alt p q) s w ↔ Derives g p s w ∨ Derives g q s w :=
  ⟨fun h => by cases h <;> simp_all, fun h => h.elim .left .right⟩

@[simp] theorem read_cons :
    Derives g (.read a p) s (b::w) ↔ a = b ∧ Derives g p s w := by
  constructor
  · intro h; cases h; exact ⟨rfl,by assumption⟩
  · rintro ⟨rfl,h⟩; exact .read h

@[simp] theorem read_nil : ¬ Derives g (.read a p) s [] := fun h => by cases h

@[simp] theorem eps : Derives g .eps s w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .eps

@[simp] theorem push : Derives g (.push f p) s w ↔ Derives g p (f::s) w :=
  ⟨fun h => by cases h; assumption, .push⟩

@[simp] theorem pop : Derives g (.pop f p) (k::s) w ↔ f = k ∧ Derives g p s w := by
  constructor
  · intro h; cases h; exact ⟨rfl,by assumption⟩
  · rintro ⟨rfl,h⟩; exact .pop h

@[simp] theorem pop_nil : ¬ Derives g (.pop f p) [] w := fun h => by cases h

theorem cat : Derives g (.cat p q) s w ↔
    ∃ u v, w = u ++ v ∧ Derives g p s u ∧ Derives g q s v := by
  constructor
  · intro h; cases h with | cat a b => exact ⟨_,_,rfl,a,b⟩
  · rintro ⟨u,v,rfl,a,b⟩; exact .cat a b

end CM.CIG
