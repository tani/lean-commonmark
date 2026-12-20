import CM.Ext.Look

/-!
# Ordered choice on finite lookahead predicates

A guard commits to its alternative before expansion. In particular,
subsequent failure (including an inapplicable stack operation) does not
cause backtracking to a later guard. No test here asks whether a separate
indexed derivation exists. Priority by key can select a whole family of
productions at once. Unrelated symbols can retain unrestricted guards.
-/
namespace CM.IG.Look

variable {N F T Q K : Type}

abbrev Cases (K Q : Type) := List (K × (Q → Bool))

def choose (guards : Cases K Q) (q : Q) : Option K :=
  guards.findSome? fun (k,test) => if test q then some k else none

inductive Winner (q : Q) : Cases K Q → K → Prop where
  | hit {k test rest} : test q = true → Winner q ((k,test) :: rest) k
  | skip {k test rest out} : test q = false → Winner q rest out →
      Winner q ((k,test) :: rest) out

theorem choose_iff (guards : Cases K Q) (q : Q) (k : K) :
    choose guards q = some k ↔ Winner q guards k := by
  constructor
  · induction guards with
    | nil => simp [choose]
    | cons a guards ih =>
      obtain ⟨k',test⟩ := a
      cases h : test q with
      | false =>
        intro ok
        apply Winner.skip h
        apply ih
        simpa [choose,h] using ok
      | true =>
        intro ok
        have eq : k' = k := by simpa [choose,h] using ok
        subst k
        exact .hit h
  · intro d
    induction d with
    | hit h => simp [choose,h]
    | skip h _ ih => simpa [choose,h] using ih

theorem Winner.unique {q : Q} {guards : Cases K Q} {a b : K}
    (ha : Winner q guards a) (hb : Winner q guards b) : a = b :=
  Option.some.inj (((choose_iff _ _ _).mpr ha).symm.trans ((choose_iff _ _ _).mpr hb))

/-- Any number of productions may share the winning key. -/
def priorityBy [DecidableEq K] (key : Rule N F T → K) (guards : Cases K Q) : Guard N F T Q :=
  fun r q => decide (choose guards q = some (key r))

theorem priorityBy_iff [DecidableEq K] (key : Rule N F T → K) (guards : Cases K Q)
    (r : Rule N F T) (q : Q) :
    priorityBy key guards r q = true ↔ Winner q guards (key r) := by
  rw [priorityBy,decide_eq_true_eq,choose_iff]

def lhs : Rule N F T → N
  | .copy x _ | .push x .. | .pop x .. => x

def alternatives [DecidableEq N] (g : Grammar N F T) (allow : Guard N F T Q)
    (x : N) : Cases (Rule N F T) Q :=
  g.rules.map fun a => (a,fun q => decide (lhs a = x) && allow a q)

/-- Order competing guards by the grammar's production list, separately
for each left-hand side. -/
def priority [DecidableEq N] [DecidableEq F] [DecidableEq T]
    (g : Grammar N F T) (allow : Guard N F T Q) : Guard N F T Q :=
  fun r => priorityBy id (alternatives g allow (lhs r)) r

theorem priority_iff [DecidableEq N] [DecidableEq F] [DecidableEq T]
    (g : Grammar N F T) (allow : Guard N F T Q) (r : Rule N F T) (q : Q) :
    priority g allow r q = true ↔ Winner q (alternatives g allow (lhs r)) r :=
  priorityBy_iff id _ r _

theorem priority_conservative [DecidableEq N] [DecidableEq F] [DecidableEq T]
    (g : Grammar N F T) (m : DFA Q T) (allow : Guard N F T Q) :
    ∃ h : Grammar (Tag N Q) F T,
      ∀ w, h.Generates w ↔ Generates g m (priority g allow) w :=
  ⟨_,compile_iff _ _ _⟩

theorem priorityBy_conservative [DecidableEq K] (g : Grammar N F T)
    (m : DFA Q T) (key : Rule N F T → K) (guards : Cases K Q) :
    ∃ h : Grammar (Tag N Q) F T,
      ∀ w, h.Generates w ↔ Generates g m (priorityBy key guards) w :=
  ⟨_,compile_iff _ _ _⟩

end CM.IG.Look
