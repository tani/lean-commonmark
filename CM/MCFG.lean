import Std

/-!
# Multiple context-free grammars in a tuple-expression syntax

A nonterminal is a natural number paired with its fan-out. Every occurrence
of a call is an independent daughter. A rule's right-hand side builds a
tuple from daughter tuples and constant components, using a linear program.
There is no operation which duplicates a daughter component.

For a conventional rule with arbitrarily many daughters, first take their
tuple product along with singleton letters and empty words. Rotate and
swap generate all permutations (conjugating swap by a rotation gives the
adjacent transpositions). Drop unused components, then permute and merge to
form each output string. Conversely each operation below can be inlined
as a tuple of linear string expressions. The syntax allows arbitrary
finite fan-out and rule rank, and includes component deletion.
-/
namespace CM

inductive TupleExpr (T : Type) where
  | eps
  | lit (t : T)
  | call (name fan : Nat)
  | prod (left right : TupleExpr T)
  | swap (body : TupleExpr T)
  | rot (body : TupleExpr T)
  | merge (body : TupleExpr T)
  | drop (body : TupleExpr T)
  deriving Repr

namespace TupleExpr
variable {T : Type}

def arity : TupleExpr T → Nat
  | .eps | .lit _ => 1
  | .call _ d => d
  | .prod l r => l.arity + r.arity
  | .swap e | .rot e => e.arity
  | .merge e | .drop e => e.arity - 1

def sub : TupleExpr T → List (TupleExpr T)
  | .eps => [.eps]
  | .lit t => [.lit t]
  | .call x d => [.call x d]
  | .prod l r => .prod l r :: (l.sub ++ r.sub)
  | .swap e => .swap e :: e.sub
  | .rot e => .rot e :: e.sub
  | .merge e => .merge e :: e.sub
  | .drop e => .drop e :: e.sub

theorem self_mem_sub (e : TupleExpr T) : e ∈ e.sub := by
  cases e <;> simp [sub]

end TupleExpr

structure MCFG (T : Type) where
  start : Nat
  rules : List (Nat × TupleExpr T)

namespace MCFG
variable {T : Type} (g : MCFG T)
abbrev Tuple (T : Type) := List (List T)

/-- A call is identified by its name and arity. An impossible operation
(e.g. swapping a singleton) has no derivation. -/
inductive Yields : TupleExpr T → Tuple T → Prop where
  | eps : Yields .eps [[]]
  | lit {t} : Yields (.lit t) [[t]]
  | call {x rhs ws} : (x, rhs) ∈ g.rules → Yields rhs ws → Yields (.call x rhs.arity) ws
  | prod {l r u v} : Yields l u → Yields r v → Yields (.prod l r) (u ++ v)
  | swap {e x y zs} : Yields e (x :: y :: zs) → Yields (.swap e) (y :: x :: zs)
  | rot {e x zs} : Yields e (x :: zs) → Yields (.rot e) (zs ++ [x])
  | merge {e x y zs} : Yields e (x :: y :: zs) → Yields (.merge e) ((x ++ y) :: zs)
  | drop {e x zs} : Yields e (x :: zs) → Yields (.drop e) zs

def Generates (w : List T) : Prop := g.Yields (.call g.start 1) [w]

theorem Yields.length {g : MCFG T} {e : TupleExpr T} {ws : Tuple T}
    (d : g.Yields e ws) : ws.length = e.arity := by
  induction d <;> simp_all [TupleExpr.arity] <;> omega

/-- Finite set of local control states of the rule expressions. -/
def nodes := TupleExpr.call g.start 1 :: g.rules.flatMap (fun r => r.2.sub)

theorem call_child {x : Nat} {e : TupleExpr T} (mem : (x,e) ∈ g.rules) :
    e ∈ g.nodes := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem, e.self_mem_sub⟩)

/-- Subexpression closure of the finite control. -/
theorem TupleSub {e f : TupleExpr T} (h : f ∈ e.sub) : ∀ k ∈ f.sub, k ∈ e.sub := by
  induction e with
  | eps | lit | call => simp [TupleExpr.sub] at h; subst f; simp
  | prod l r left right =>
    simp only [TupleExpr.sub, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simp [TupleExpr.sub]
    · exact fun k m => .inr (.inl (left h _ m))
    · exact fun k m => .inr (.inr (right h _ m))
  | swap e ih | rot e ih | merge e ih | drop e ih =>
    simp only [TupleExpr.sub, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simp [TupleExpr.sub]
    · exact fun k m => .inr (ih h _ m)

theorem child {e k : TupleExpr T} (m : e ∈ g.nodes) (h : k ∈ e.sub) : k ∈ g.nodes := by
  simp only [nodes, List.mem_cons, List.mem_flatMap] at *
  rcases m with rfl | ⟨r,mr,hr⟩
  · left; simpa [TupleExpr.sub] using h
  · exact .inr ⟨r,mr,TupleSub hr _ h⟩

end MCFG
end CM
