import CM.Meet.Collision

/-!
# The displayed countable intersection cannot be truncated

The size theorem concerns grammars presenting the particular intermediate
languages *on every word*. It does not rule out a different presentation
of the limit agreeing with each stage only on its short words.
-/
namespace CM.Meet
open IG Sync Sync.Choices

theorem strict (n : Nat) :
    ∃ w, w.length = n+1 ∧ stage n w ∧ ¬stage (n+1) w := by
  obtain ⟨w,l,yes,no⟩ := gap n
  have e : w.length = n+1 := by simpa [source] using l
  refine ⟨w,e,(stage_iff _ _).mpr ⟨yes,fun h => by omega⟩,?_⟩
  exact fun h => no ((exact (Nat.le_of_eq e)).mp h)

theorem no_finite_subfamily (ns : List Nat) :
    ∃ w, Refined.left w ∧ Refined.right w ∧ (∀ n ∈ ns, firstFactor n w) ∧
      ¬ language w := by
  obtain ⟨w,sizeW,yes,no⟩ := strict ns.sum
  refine ⟨w,yes.2.1,yes.2.2,fun n hn => ?_,fun h => no (covers h)⟩
  have le : n ≤ ns.sum := by
    clear yes no sizeW
    induction ns with
    | nil => contradiction
    | cons i ns ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | h
      · omega
      · have := ih h; omega
  exact (descending le yes).1

/-- Each candidate that ever contains a stage already contains one
common stage. This uses only finiteness and the descending chain. -/
private theorem stabilizes (ps : List (Lang Letter)) :
    ∃ n : Nat, ∀ p ∈ ps, ∀ m, (∀ w, stage m w → p w) → ∀ w, stage n w → p w := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons q ps ih =>
    obtain ⟨n,tail⟩ := ih
    have head : ∃ k, ∀ m, (∀ w, stage m w → q w) → ∀ w, stage k w → q w := by
      by_cases ex : ∃ k, ∀ w, stage k w → q w
      · obtain ⟨k,h⟩ := ex
        exact ⟨k,fun _ _ => h⟩
      · exact ⟨0,fun m h => False.elim (ex ⟨m,h⟩)⟩
    obtain ⟨k,first⟩ := head
    refine ⟨max k n,fun p hp m h w yes => ?_⟩
    rcases List.mem_cons.mp hp with rfl | t
    · exact first m h w (descending (Nat.le_max_left _ _) yes)
    · exact tail p t m h w (descending (Nat.le_max_right _ _) yes)

/-- Even allowing arbitrarily many factors, *any* presentation of a
sufficiently late stage must use a grammar larger than the budget. -/
theorem growth (b : Nat) :
    ∃ n, ∀ m, n ≤ m → ∀ ps : List (Machine Letter),
      (∀ w, stage m w ↔ ∀ g ∈ ps, g.Generates w) → ∃ g ∈ ps, b < size g := by
  obtain ⟨k,stab⟩ := stabilizes (candidates alphabet b)
  obtain ⟨w,_,yes,no⟩ := strict k
  refine ⟨k+1,fun m le ps eq => ?_⟩
  apply Classical.byContradiction
  intro h
  apply no
  apply descending le
  apply (eq w).mpr
  intro g hg
  have small : size g ≤ b := Nat.le_of_not_gt (fun lt => h ⟨g,hg,lt⟩)
  exact stab _ ((candidate_iff _ _ _).mpr ⟨g,small,rfl⟩) m
    (fun u hu => (eq u).mp hu g hg) w yes

end CM.Meet
