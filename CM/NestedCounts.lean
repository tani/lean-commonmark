import CM.Nested
import CM.NonMCFL

/-!
# Ordinary symbol counts for nested list indentation

There are n plus signs on the first line, one space after each, k lines
ending in x and a single line ending in y. All k+1 later lines contain
exactly 2n spaces. Counting the original characters therefore exposes
the product directly, without assigning positional tags to the source.
-/

namespace CM.Nested

def parikh (w : Chars) : Multi.Counts := (w.count '+', w.count ' ', w.count 'x')

def Image (v : Multi.Counts) : Prop := ∃ w, Raw w ∧ parikh w = v

private theorem mark_counts (n : Nat) : parikh (marks n) = (n,n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [parikh] at ih
    simp [marks, parikh, ih.1, ih.2.1, ih.2.2]

private theorem row_counts (n k : Nat) :
    parikh ((List.replicate k (2*n)).flatMap (fun m => row m 'x' ++ ['\n'])) =
      (0, n * (2*k), k) := by
  induction k with
  | zero => simp [parikh]
  | succ k ih =>
    simp [parikh, row] at ih
    simp [List.replicate_succ, parikh, row, List.count_replicate,
          ih.1, ih.2.1, ih.2.2, Nat.mul_succ, Nat.mul_add]
    all_goals omega

theorem source_counts (n k : Nat) :
    parikh (source n (List.replicate k (2*n)) (2*n)) = (n, n * (2*k+3), k) := by
  have hm := mark_counts n
  have hr := row_counts n k
  simp [parikh, row] at hm hr
  simp [source, parikh, header, ticks, row, List.count_replicate,
        hm.1, hm.2.1, hm.2.2, hr.1, hr.2.1, hr.2.2, Nat.mul_add]
  all_goals omega

theorem image_iff (n M k : Nat) : Image (n,M,k) ↔ M = n * (2*k+3) := by
  constructor
  · rintro ⟨w, ⟨i,j,rfl⟩, eq⟩
    rw [source_counts] at eq
    cases eq
    rfl
  · rintro rfl
    exact ⟨_, ⟨n,k,rfl⟩, source_counts n k⟩

theorem image_finite : Multi.BoundedFibers Image := by
  intro n k
  exact ⟨n * (2*k+3), fun M h => Nat.le_of_eq ((image_iff n M k).mp h)⟩

/-- On the diagonal n = k = K+1, the number of spaces exceeds every
proposed linear bound with coefficient K on the other two counts. -/
theorem no_linear_bound (K : Nat) :
    ∃ w : Chars, Raw w ∧ K*(w.count '+' + w.count 'x' + 1) < w.count ' ' := by
  let n := K+1
  obtain ⟨w,hw,eq⟩ := (image_iff n (n * (2*n+3)) n).mpr rfl
  change (w.count '+', w.count ' ', w.count 'x') = _ at eq
  simp only [Prod.mk.injEq] at eq
  refine ⟨w,hw,?_⟩
  rw [eq.1, eq.2.1, eq.2.2]
  calc
    K*(n+n+1) < n*(n+n+1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) (by omega)
    _ ≤ n*(2*n+3) := Nat.mul_le_mul_left n (by omega)

theorem nonsemilinear : ¬ Multi.Semilinear Image := by
  intro h
  obtain ⟨K,rate⟩ := Multi.semilinear_growth h image_finite
  obtain ⟨w,hw,lt⟩ := no_linear_bound K
  exact Nat.not_le_of_gt lt (rate _ _ _ ⟨w,hw,rfl⟩)

/-- A single state suffices. Its first weight counts plus signs and x's,
and its second weight counts spaces. -/
def letters : Counter Char Unit where
  states := [()]
  all := by simp
  step _ t := ((), (if t = '+' then 1 else 0) + (if t = 'x' then 1 else 0),
                      if t = ' ' then 1 else 0)
  cap := 1
  bound := by intro _ _; dsimp; split <;> decide

theorem letters_run (w : Chars) :
    letters.run () w = ((), w.count '+' + w.count 'x', w.count ' ') := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [Counter.run]
    simp only [letters] at ih ⊢
    rw [ih]
    simp [letters, List.count_cons]
    omega

theorem raw_not_mcfl : ¬ Multi.MCFL Raw := by
  rintro ⟨g,e⟩
  have bounded : ∀ a, ∃ N, ∀ b w, g.Generates w →
      letters.run () w = ((),a,b) → b ≤ N := by
    intro a
    refine ⟨a * (2*a+3), ?_⟩
    intro b w hw count
    rw [letters_run] at count
    cases count
    have cell : Image (w.count '+', w.count ' ', w.count 'x') := ⟨w, (e w).mp hw, rfl⟩
    rw [(image_iff _ _ _).mp cell]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨K,hK⟩ := g.bounded letters () () bounded
  obtain ⟨w,hw,lt⟩ := no_linear_bound K
  exact Nat.not_le_of_gt lt (hK _ _ w ((e w).mpr hw) (letters_run w))

end CM.Nested
