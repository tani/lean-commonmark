import CM.Fence
import CM.Tree

/-! Passage of the fence witnesses through actual CommonMark preprocessing. -/
namespace CM
open BlockGrammar

private theorem normalize_clean_aux {xs : Chars} (acc : Chars)
    (clean : ∀ c ∈ xs, c ≠ '\r' ∧ c ≠ '\x00') :
    normalizeRev xs false acc = acc.reverse ++ xs := by
  induction xs generalizing acc with
  | nil => simp [normalizeRev]
  | cons c cs ih =>
    obtain ⟨h₁, h₂⟩ := clean c (by simp)
    have rest : ∀ a ∈ cs, a ≠ '\r' ∧ a ≠ '\x00' :=
      fun a ha => clean a (List.mem_cons_of_mem _ ha)
    have h₃ : (c == '\r') = false := by simp [h₁]
    simp [normalizeRev, h₁, h₂, h₃, ih _ rest]

theorem normalize_clean {xs : Chars} (h : ∀ c ∈ xs, c ≠ '\r' ∧ c ≠ '\x00') :
    normalize (String.mk xs) = String.mk xs := by
  simp [normalize, normalize_clean_aux _ h]

theorem sample_normalized (n m k : Nat) :
    normalize (String.mk (sample n m k)) = String.mk (sample n m k) := by
  apply normalize_clean
  intro c h
  simp [sample, ticks, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> decide

theorem sample_length (n m k : Nat) :
    (normalize (String.mk (sample n m k))).length = n + m + k + 5 := by
  rw [sample_normalized]
  simp [sample, ticks]
  omega

private theorem split_ticks (n : Nat) (rest line : Chars) (acc : Source) :
    splitLines (ticks n ++ '\n' :: rest) line acc =
    splitLines rest [] (acc.push (line.reverse ++ ticks n)) := by
  induction n generalizing line with
  | zero => simp [ticks, splitLines]
  | succ n ih =>
    rw [show ticks (n+1) = '~' :: ticks n by simp [ticks, List.replicate_succ]]
    simp [splitLines, ih]

theorem sample_input (n m k : Nat) :
    splitSource (normalize (String.mk (sample n m k))) = #[ticks n, ticks m, ticks k, ['x']] := by
  rw [sample_normalized]
  simp only [splitSource, show ∀ xs, (String.mk xs).toList = xs from fun _ => rfl, sample, List.append_assoc,
             List.cons_append, List.nil_append]
  rw [split_ticks, split_ticks, split_ticks]
  simp [splitLines]
end CM
