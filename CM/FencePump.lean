import CM.Fence
import CM.Pumping
/-!
The adversarial document has runs of lengths p+4, p+3 and p+4. Pumping
both ways forces their increments to be equal. A pumping window touching
the first and last runs would contain the entire middle run.
-/
namespace CM
namespace FencePump

/-- Number of line endings. -/
def lines : Chars → Nat
  | [] => 0
  | x :: xs => (if x = '\n' then 1 else 0) + lines xs

/-- Number of tildes in line j, with i line endings before the fragment. -/
def band (j : Nat) : Nat → Chars → Nat
  | _, [] => 0
  | i, x :: xs =>
    (if i = j ∧ x = '~' then 1 else 0) +
    band j (i + if x = '\n' then 1 else 0) xs

theorem lines_append (a b : Chars) : lines (a ++ b) = lines a + lines b := by
  induction a with
  | nil => simp [lines]
  | cons x xs ih => simp [lines, ih, Nat.add_assoc]

theorem band_append (j i : Nat) (a b : Chars) :
    band j i (a ++ b) = band j i a + band j (i + lines a) b := by
  induction a generalizing i with
  | nil => simp [lines, band]
  | cons x xs ih => simp [lines, band, ih, Nat.add_assoc]

theorem lines_ticks (n : Nat) : lines (ticks n) = 0 := by
  unfold ticks
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, lines, ih]

theorem band_ticks (j i n : Nat) : band j i (ticks n) = if i = j then n else 0 := by
  unfold ticks
  induction n with
  | zero => simp [band]
  | succ n ih =>
    by_cases h : i = j
    · subst i; simp [List.replicate_succ, band, ih, Nat.add_comm]
    · simp [List.replicate_succ, band, h, ih]

theorem sample_lines (n m k : Nat) : lines (sample n m k) = 4 := by
  simp [sample, lines_append, lines_ticks, lines]

theorem sample_bands (n m k : Nat) :
    band 0 0 (sample n m k) = n ∧ band 1 0 (sample n m k) = m ∧
    band 2 0 (sample n m k) = k := by
  simp [sample, band_append, lines_append, lines_ticks, band_ticks, lines, band]

theorem sample_length (n m k : Nat) : (sample n m k).length = n + m + k + 5 := by
  simp [sample, ticks]
  omega

theorem band_le (j i : Nat) (xs : Chars) : band j i xs ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [band]
  | cons x xs ih =>
    specialize ih (i + if x = '\n' then 1 else 0)
    rw [band, List.length_cons]
    split <;> omega

theorem band_absent {j i : Nat} {xs : Chars} (h : j < i ∨ i + lines xs < j) :
    band j i xs = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [lines] at h
    rw [band, ih (by omega)]
    split <;> omega

/-- If no LF is pumped, each line's count varies affinely. -/
theorem balanced (j : Nat) (a b c d e : Chars) (hb : lines b = 0) (hd : lines d = 0) :
    band j 0 (a ++ c ++ e) + band j 0 (a ++ (b ++ b) ++ c ++ (d ++ d) ++ e) =
    2 * band j 0 (a ++ b ++ c ++ d ++ e) := by
  simp only [band_append, lines_append, hb, hd, Nat.add_zero]
  omega

/-- A short window cannot reach both outside runs. -/
theorem localize (a w e : Chars) (hs : w.length < band 1 0 (a ++ w ++ e)) :
    0 < lines a ∨ lines a + lines w < 2 := by
  apply Classical.byContradiction
  intro h
  have ha : band 1 0 a = 0 := band_absent (by omega)
  have he : band 1 (lines a + lines w) e = 0 := band_absent (by omega)
  simp only [band_append, lines_append, Nat.zero_add, ha, he, Nat.add_zero] at hs
  exact (Nat.not_lt_of_ge (band_le _ _ _)) hs

theorem unchanged (a b c d e : Chars)
    (hs : (b ++ c ++ d).length < band 1 0 (a ++ b ++ c ++ d ++ e))
    (hb : lines b = 0) (hd : lines d = 0) :
    band 0 0 (a ++ c ++ e) = band 0 0 (a ++ b ++ c ++ d ++ e) ∨
    band 2 0 (a ++ c ++ e) = band 2 0 (a ++ b ++ c ++ d ++ e) := by
  have h := localize a (b ++ c ++ d) e (by simpa only [List.append_assoc] using hs)
  simp only [lines_append, hb, hd, Nat.add_zero, Nat.zero_add] at h
  suffices ∀ j : Nat, (j < lines a ∨ lines a + lines c < j) →
      band j 0 (a ++ c ++ e) = band j 0 (a ++ b ++ c ++ d ++ e) by
    rcases h with h | h
    · exact Or.inl (this 0 (Or.inl h))
    · exact Or.inr (this 2 (Or.inr h))
  intro j h'
  have h₁ : band j (lines a) b = 0 := band_absent (by omega)
  have h₂ : band j (lines a + lines c) d = 0 := band_absent (by omega)
  simp only [band_append, lines_append, hb, hd, Nat.add_zero, Nat.zero_add, h₁, h₂]

/-- Pumping both ways at a word tight for both inequalities must preserve
both equalities. If one outside length is fixed the total lengths coincide. -/
theorem rigid (p l m r L M R : Nat)
    (down₁ : m < l) (down₂ : l ≤ r) (up₁ : M < L) (up₂ : L ≤ R)
    (h₁ : l + L = 2 * (p + 4)) (h₂ : m + M = 2 * (p + 3))
    (h₃ : r + R = 2 * (p + 4)) (h₄ : l = p + 4 ∨ r = p + 4) :
    l + m + r + 5 = p + 4 + (p + 3) + (p + 4) + 5 := by
  omega

end FencePump
open FencePump

/-- The selected class of fenced documents violates the CFL pumping lemma. -/
theorem fence_not_pumping : ¬ Pumping FenceSlice := by
  rintro ⟨p, _, pump⟩
  obtain ⟨a,b,c,d,e, hw, hshort, hpos, iter⟩ :=
    pump (sample (p+4) (p+3) (p+4)) ⟨_,_,_,rfl, by omega, by omega, by omega⟩
      (by rw [sample_length]; omega)
  have down : FenceSlice (a ++ c ++ e) := by simpa using iter 0
  have up : FenceSlice (a ++ (b ++ b) ++ c ++ (d ++ d) ++ e) := by
    simpa [List.replicate_succ] using iter 2
  obtain ⟨l,m,r, low, _, d₁,d₂⟩ := down
  obtain ⟨L,M,R, high, _, u₁,u₂⟩ := up
  have hlines : lines b = 0 ∧ lines d = 0 := by
    have h := congrArg lines hw
    have g := congrArg lines low
    simp only [sample_lines, lines_append] at h g
    omega
  have b₀ := balanced 0 a b c d e hlines.1 hlines.2
  have b₁ := balanced 1 a b c d e hlines.1 hlines.2
  have b₂ := balanced 2 a b c d e hlines.1 hlines.2
  have fixed := unchanged a b c d e (by
    rw [← hw, (sample_bands _ _ _).2.1]
    omega) hlines.1 hlines.2
  simp only [← hw, low, high, (sample_bands _ _ _).1, (sample_bands _ _ _).2.1,
    (sample_bands _ _ _).2.2] at b₀ b₁ b₂ fixed
  have equal := rigid p l m r L M R d₁ d₂ u₁ u₂ b₀ b₁ b₂ fixed
  have h := congrArg List.length hw
  have g := congrArg List.length low
  simp only [sample_length, List.length_append] at h g hpos
  omega

end CM
