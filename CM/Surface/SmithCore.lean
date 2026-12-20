import CM.Indexed

/-! Marked branches of an indexed derivation, decomposed at matched
push and pop operations. A distinguished final state emits ε and
permits a branch to descend to the empty stack after its last leaf. -/
namespace CM.IG.Smith
variable {N F T : Type} (g : Grammar N F T) (m : T → Bool)

def mass (w : List T) : Nat := (w.filter m).length

@[simp] theorem mass_append (u v : List T) : mass m (u ++ v) = mass m u + mass m v := by
  simp [mass]

@[simp] theorem mass_nil : mass m [] = 0 := rfl

def D : Option N → List F → List T → Prop
  | some x, s, w => g.Derives x s w
  | none, _, w => w = []

def profile (s : List F) (x : N) (b : Bool) : Prop :=
  ∃ w, g.Derives x s w ∧ (b = true → 0 < mass m w)

def Context (x : Option N) (s : List F) (y : Option N) (t : List F)
    (l r : List T) : Prop := ∀ w, D g y t w → D g x s (l ++ w ++ r)

def Edge (s : List F) (x y : Option N) (b : Nat) : Prop :=
  ∀ t, profile g m t = profile g m s →
    ∃ l r, b ≤ mass m l + mass m r ∧ Context g x t y t l r

def Pop (s : List F) (f : F) (x y : Option N) (b : Nat) : Prop :=
  ∀ t, profile g m t = profile g m s →
    ∃ l r, b ≤ mass m l + mass m r ∧ Context g x (f::t) y t l r

inductive Loop : List F → Option N → Option N → Nat → Prop where
  | nil {s x} : Loop s x x 0
  | flat {s x y b} (h : Edge g m s x y b) (bound : b ≤ 1) : Loop s x y b
  | trans {s x y z i j} (left : Loop s x y i) (right : Loop s y z j) :
      Loop s x z (i+j)
  | lift {s x y f u v i b} (push : ∀ t, Context g x t u (f::t) [] [])
      (inner : Loop (f::s) u v i) (pop : Pop g m s f v y b) (bound : b ≤ 1) :
      Loop s x y (i+b)

def Productive (x : Option N) (s : List F) : Prop := ∃ w, D g x s w

def Reach (x : Option N) (s : List F) : Prop :=
  ∃ l r, Context g (some g.start) [] x s l r

abbrev Label (N : Type) := Option N × Option N × (N → Bool → Prop)

def label (s : List F) (x y : Option N) : Label N := (x,y,profile g m s)

/-- Far apart means that every contiguous factor with two marks has
at least the prescribed length. -/
def Apart (d : Nat) (w : List T) : Prop :=
  ∀ a b c, w = a ++ b ++ c → 2 ≤ mass m b → d ≤ b.length

def Rare (L : List T → Prop) : Prop :=
  ∀ d, ∃ k, ∀ w, L w → k ≤ mass m w → Apart m d w

end CM.IG.Smith
