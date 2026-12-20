import Std

/-!
# Binary trees with two additive weights

A state may be any object. Only explicitly listed states occur in trees.
A leaf emits a nonnegative pair, whose second component is bounded by `cap`.
Internal nodes pass the weights through or add the two pairs.
-/
namespace CM.Bound

structure System (X : Type) where
  states : List X
  base : X → Nat → Nat → Prop
  one : X → X → Prop
  two : X → X → X → Prop
  cap : Nat
  base_le : ∀ x a b, base x a b → b ≤ cap

variable {X : Type}
inductive Derives (g : System X) : X → Nat → Nat → Prop where
  | leaf {x a b} : x ∈ g.states → g.base x a b → Derives g x a b
  | unary {x y a b} : x ∈ g.states → g.one x y → Derives g y a b → Derives g x a b
  | binary {x y z a b c d} : x ∈ g.states → g.two x y z →
      Derives g y a b → Derives g z c d → Derives g x (a+c) (b+d)

end CM.Bound
