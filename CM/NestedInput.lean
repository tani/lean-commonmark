import CM.Nested

/-! Nested-list witnesses survive the actual CommonMark normalization and
line splitter. The available recursion depth covers all leading markers. -/
namespace CM.Nested
open BlockGrammar

private theorem marks_chars {n : Nat} {c : Char} (h : c ∈ marks n) : c = '+' ∨ c = ' ' := by
  induction n with
  | zero => simp [marks] at h
  | succ n ih =>
    simp [marks] at h
    rcases h with hg | hg | hg
    · exact Or.inl hg
    · exact Or.inr hg
    · exact ih hg

private theorem normalized (n : Nat) (ms : List Nat) (j : Nat) :
    normalize (String.mk (source n ms j)) = String.mk (source n ms j) := by
  apply normalize_clean
  intro c h
  simp [source, header, row, ticks, List.mem_replicate] at h
  rcases h with hm | ⟨_,rfl⟩ | rfl | ⟨_,_,⟨_,rfl⟩ | rfl | rfl⟩ | ⟨_,rfl⟩ | rfl | rfl
  · rcases marks_chars hm with rfl|rfl <;> decide
  all_goals decide

private theorem split_lf (u v line : Chars) (acc : Source) (h : '\n' ∉ u) :
    splitLines (u ++ '\n' :: v) line acc =
      splitLines v [] (acc.push (line.reverse ++ u)) := by
  induction u generalizing line with
  | nil => simp [splitLines]
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitLines, Ne.symm h.1, ih _ h.2]

private theorem split_tail (ms : List Nat) (j : Nat) (acc : Source) :
    splitLines ((ms.flatMap (fun m => row m 'x' ++ ['\n'])) ++ (row j 'y' ++ ['\n'])) [] acc =
      (acc.toList ++ (ms.map (fun m => row m 'x') ++ [row j 'y'])).toArray := by
  induction ms generalizing acc with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append]
    rw [split_lf _ _ _ _ (by simp [row, List.mem_replicate])]
    simp [splitLines, ← Array.push_toList]
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [split_lf _ _ _ _ (by simp [row, List.mem_replicate]), ih]
    simp

theorem source_input (n : Nat) (ms : List Nat) (j : Nat) :
    splitSource (normalize (String.mk (source n ms j))) = lines n ms j := by
  rw [normalized]
  simp only [splitSource, show ∀ xs, (String.mk xs).toList = xs from fun _ => rfl,
    source, List.append_assoc, List.cons_append, List.nil_append]
  have off : '\n' ∉ header n := by
    have hn : '\n' ∉ marks n := by
      intro h
      have := marks_chars h
      contradiction
    simp [header, ticks, hn, List.mem_replicate]
  rw [split_lf _ _ _ _ off, split_tail]
  simp [lines]

theorem depth (n : Nat) (ms : List Nat) (j : Nat) :
    n ≤ (normalize (String.mk (source n ms j))).length := by
  rw [normalized]
  have large : n ≤ (marks n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => simp only [marks, List.length_cons]; omega
  simp [source, header]
  omega

end CM.Nested
