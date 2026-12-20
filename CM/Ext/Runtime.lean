import CM.Indexed

/-!
# Specializing the certificate checker

The key need not be injective. Each bucket retains the original productions
and the final comparison is exact. The proof also covers invalid certificates.
-/
namespace CM.IG
local instance [Hashable α] [Hashable β] : Hashable (α ⊕ β) :=
  ⟨fun x => match x with
    | .inl a => mixHash 0 (hash a)
    | .inr b => mixHash 1 (hash b)⟩

deriving instance Hashable for Rule

variable {N F T : Type}

structure Table (g : Grammar N F T) where
  contains : Rule N F T → Bool
  correct : ∀ r, contains r = true ↔ r ∈ g.rules

namespace Table
variable [DecidableEq N] [DecidableEq F] [DecidableEq T]

def partition (g : Grammar N F T) {n : Nat} (key : Rule N F T → Fin n) : Table g :=
  let buckets := Array.ofFn (fun i => g.rules.filter (fun r => key r == i))
  ⟨fun r => decide (r ∈ buckets[(key r).val]'(by simp [buckets])), by
    intro r
    simp [buckets, Array.getElem_ofFn]⟩

def hashed (g : Grammar N F T) [Hashable N] [Hashable F] [Hashable T] : Table g :=
  partition g (n := 127) fun r => ⟨(hash r).toNat % 127,Nat.mod_lt _ (by decide)⟩

variable {g : Grammar N F T} (a : Table g)

def check (cert : List (Rule N F T)) (w : List T) : Bool :=
  Grammar.checkBy a.contains g.start cert w

@[simp] theorem check_eq (cert : List (Rule N F T)) (w : List T) :
    a.check cert w = g.check cert w :=
  g.checkBy_eq_check a.contains a.correct cert w
end Table
end CM.IG
