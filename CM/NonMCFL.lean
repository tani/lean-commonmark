import CM.MCProjection
import CM.Nonsemi
import CM.MultiFSM

/-!
# A non-MCFL observation of the full parser

The proof uses a finite-state weighted projection of arbitrary linear
tuple derivations. No closure axiom or external Parikh theorem is needed.
The one-state specialization counts characters on the tagged alphabet.
-/
namespace CM.Multi

def MCFL (P : Chars → Prop) : Prop :=
  ∃ g : MCFG Char, ∀ w, g.Generates w ↔ P w

/-- This hypothesis mentions just the rows on which the fence law matters.
The behavior everywhere outside that regular family can be arbitrary. -/
theorem fence_lower_bound (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) :
    ¬ MCFL P := by
  rintro ⟨g,e⟩
  have h := fun n ms h => (e _).trans (law n ms h)
  exact FSM.no_linear g.Generates h
    (g.bounded FSM.counter .start .done (FSM.bounded g.Generates h))

theorem observed_not_mcfl : ¬ MCFL Observed :=
  fence_lower_bound _ observed_iff

theorem parser_not_mcfl :
    ¬ MCFL (fun w => seesX (CM.parse (String.mk w))) :=
  fence_lower_bound _ fun n ms h => (observed_parse _).symm.trans (observed_iff n ms h)

theorem raw_not_mcfl : ¬ MCFL Raw :=
  fence_lower_bound _ FSM.raw_iff

def letters : Counter Char Unit where
  states := [()]
  all := by simp
  step _ t := ((), (if t = 'a' then 1 else 0) + (if t = 'c' then 1 else 0),
                      if t = 'b' then 1 else 0)
  cap := 1
  bound := by intro _ _; dsimp; split <;> decide

theorem letters_run (w : Chars) :
    letters.run () w = ((), w.count 'a' + w.count 'c', w.count 'b') := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [Counter.run]
    simp only [letters] at ih ⊢
    rw [ih]
    simp [letters, List.count_cons]
    omega

theorem tagged_not_mcfl : ¬ MCFL Tagged := by
  rintro ⟨g,e⟩
  have bounded : ∀ a, ∃ N, ∀ b w, g.Generates w →
      letters.run () w = ((),a,b) → b ≤ N := by
    intro a
    refine ⟨a*a, ?_⟩
    intro b w hw count
    rw [letters_run] at count
    cases count
    have cell : Image (w.count 'a', w.count 'b', w.count 'c') := ⟨w, (e w).mp hw, rfl⟩
    have cap := ((image_iff _ _ _).mp cell).2
    exact Nat.le_trans cap (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨K,hK⟩ := g.bounded letters () () bounded
  obtain ⟨w,hw,lt⟩ := no_linear_bound K
  exact Nat.not_le_of_gt lt (hK _ _ w ((e w).mpr hw) (letters_run w))

end CM.Multi
