import CM.BlockProof

/-! Every physical line fits in the original string. This permits a
    per-line nesting bound drawn from the document length. -/
namespace CM.BlockGrammar

private theorem splitLines_length (limit : Nat) (xs line : Chars) (acc : Source)
    (h : line.length + xs.length ≤ limit) (bounded : ∀ l ∈ acc, l.length ≤ limit) :
    ∀ l ∈ splitLines xs line acc, l.length ≤ limit := by
  induction xs generalizing line acc with
  | nil =>
    rw [splitLines]
    split
    · exact bounded
    · intro l hl
      simp only [Array.mem_push] at hl
      rcases hl with hold | rfl
      · exact bounded _ hold
      · simpa using h
  | cons c cs ih =>
    rw [splitLines]
    simp only [List.length_cons] at h
    split
    · apply ih
      · simp; omega
      · intro l hl
        simp only [Array.mem_push] at hl
        rcases hl with hold | rfl
        · exact bounded _ hold
        · simp; omega
    · exact ih _ _ (by simp; omega) bounded

theorem splitSource_weight (s : String) (i : Nat) (h : i < (splitSource s).size) :
    (splitSource s)[i]!.length ≤ s.length := by
  rw [getElem!_pos (splitSource s) i h]
  apply splitLines_length s.length s.toList [] #[] (by simp; exact Nat.le_refl _) (by simp)
  exact Array.getElem_mem h

end CM.BlockGrammar
