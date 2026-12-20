import CM.Base

/-!
# One-sided Dyck words inside an ordinary reference definition

Only the letters '(' and ')' occur after the fixed 'p'.  The 'p' keeps the
destination nonempty, including at the empty Dyck word.  No pre-quoting,
escaping, depth cap or input-dependent alphabet enters the reduction.
-/
namespace CM.Whole

def Parens (w : Chars) : Prop := ∀ c ∈ w, c = '(' ∨ c = ')'

def balancedAt : Chars → Nat → Bool
  | [], d => d == 0
  | '(' :: w, d => balancedAt w (d+1)
  | ')' :: w, d+1 => balancedAt w d
  | _, _ => false

def Dyck (w : Chars) : Prop := balancedAt w 0 = true

instance (w : Chars) : Decidable (Dyck w) := inferInstanceAs (Decidable (balancedAt w 0 = true))

def definition (w : Chars) : Chars := "[x]: p".toList ++ w
def target (w : Chars) : Target := ⟨String.mk ('p' :: w), ""⟩

end CM.Whole
