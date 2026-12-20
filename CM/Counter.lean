import Std

namespace CM
/-- Finite-state observer with two additive outputs. Only the second output
needs a uniform bound per transition for the linear-growth lemma. -/
structure Counter (T Q : Type) where
  step : Q → T → Q × Nat × Nat
  states : List Q
  all : ∀ q, q ∈ states
  cap : Nat
  bound : ∀ q c, (step q c).2.2 ≤ cap

namespace Counter
variable {T Q : Type}
def run (o : Counter T Q) : Q → List T → Q × Nat × Nat
  | p, [] => (p,0,0)
  | p, t::ts =>
    let (q,a,b) := o.step p t
    let (r,c,d) := run o q ts
    (r,a+c,b+d)

theorem run_append (o : Counter T Q) (p : Q) (xs ys : List T) :
    o.run p (xs ++ ys) =
      let (q,a,b) := o.run p xs
      let (r,c,d) := o.run q ys
      (r,a+c,b+d) := by
  induction xs generalizing p with
  | nil => simp [run]
  | cons x xs ih => simp [run, ih, Nat.add_assoc]
end Counter
end CM
