import CM.Ext.Look

/-!
# Suffix predicates and their finite implementations

The specification of a guard is a test on the unconsumed suffix. It is
independent of the states, direction and representation used to implement
it. To eliminate such guards one must prove that a **finite** lookahead
machine realizes the specified tests. Arbitrary suffix predicates do not
come with that property.
-/
namespace CM.IG.Guard

variable {N F T Q : Type}

abbrev Predicate (N F T : Type) := Rule N F T → List T → Bool

variable (g : Grammar N F T) (m : Look.DFA Q T)
    (allowRaw : Predicate N F T) (allow : Look.Guard N F T Q)

mutual
  /-- A rule producing `w` with continuation `z` tests `w ++ z`. -/
  inductive Derives : N → List F → List T → List T → Prop where
    | copy {x rhs s w z} (mem : .copy x rhs ∈ g.rules)
        (ok : allowRaw (.copy x rhs) (w ++ z) = true)
        (children : Expands s rhs w z) : Derives x s w z
    | push {x y f s w z} (mem : .push x y f ∈ g.rules)
        (ok : allowRaw (.push x y f) (w ++ z) = true)
        (child : Derives y (f :: s) w z) : Derives x s w z
    | pop {x f rhs s w z} (mem : .pop x f rhs ∈ g.rules)
        (ok : allowRaw (.pop x f rhs) (w ++ z) = true)
        (children : Expands s rhs w z) : Derives x (f :: s) w z

  /-- For a nonterminal child, the continuation includes all later siblings. -/
  inductive Expands : List F → Form N T → List T → List T → Prop where
    | nil {s z} : Expands s [] [] z
    | terminal {t rhs s w z} (rest : Expands s rhs w z) :
        Expands s (.inr t :: rhs) (t :: w) z
    | child {x rhs s u w z} (child : Derives x s u (w ++ z))
        (rest : Expands s rhs w z) : Expands s (.inl x :: rhs) (u ++ w) z
end

def Generates (w : List T) : Prop := Derives g allowRaw g.start [] w []

theorem derives_iff_of_mem (eq : ∀ r ∈ g.rules, ∀ z, allow r (m.run z) = allowRaw r z) (x s w z) :
    Look.Derives g m allow x s w z ↔ Derives g allowRaw x s w z := by
  constructor
  · intro d
    refine Look.Derives.rec
      (motive_1 := fun x s w z _ => Derives g allowRaw x s w z)
      (motive_2 := fun s rhs w z _ => Expands g allowRaw s rhs w z)
      ?_ ?_ ?_ ?_ ?_ ?_ d
    · exact @fun _ _ _ _ _ h ok _ ih => .copy h ((eq _ h _).symm.trans ok) ih
    · exact @fun _ _ _ _ _ _ h ok _ ih => .push h ((eq _ h _).symm.trans ok) ih
    · exact @fun _ _ _ _ _ _ h ok _ ih => .pop h ((eq _ h _).symm.trans ok) ih
    · exact @fun _ _ => .nil
    · exact @fun _ _ _ _ _ _ ih => .terminal ih
    · exact @fun _ _ _ _ _ _ _ _ ih₁ ih₂ => .child ih₁ ih₂
  · intro d
    refine Derives.rec
      (motive_1 := fun x s w z _ => Look.Derives g m allow x s w z)
      (motive_2 := fun s rhs w z _ => Look.Expands g m allow s rhs w z)
      ?_ ?_ ?_ ?_ ?_ ?_ d
    · exact @fun _ _ _ _ _ h ok _ ih => .copy h ((eq _ h _).trans ok) ih
    · exact @fun _ _ _ _ _ _ h ok _ ih => .push h ((eq _ h _).trans ok) ih
    · exact @fun _ _ _ _ _ _ h ok _ ih => .pop h ((eq _ h _).trans ok) ih
    · exact @fun _ _ => .nil
    · exact @fun _ _ _ _ _ _ ih => .terminal ih
    · exact @fun _ _ _ _ _ _ _ _ ih₁ ih₂ => .child ih₁ ih₂

theorem compile_iff_of_mem (eq : ∀ r ∈ g.rules, ∀ z, allow r (m.run z) = allowRaw r z) (w : List T) :
    (Look.compile g m allow).Generates w ↔ Generates g allowRaw w := by
  rw [Look.compile_iff]
  exact derives_iff_of_mem g m allowRaw allow eq _ _ _ _

theorem compile_iff (eq : ∀ r z, allow r (m.run z) = allowRaw r z) (w : List T) :
    (Look.compile g m allow).Generates w ↔ Generates g allowRaw w :=
  compile_iff_of_mem g m allowRaw allow (fun r _ => eq r) w

end CM.IG.Guard
