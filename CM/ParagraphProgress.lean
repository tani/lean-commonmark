import CM.BlockProof

/-! Every paragraph consumes its first line and advances to a valid cursor,
    including setext headings and paragraphs containing only definitions. -/
namespace CM.BlockGrammar

private theorem range_with_index {α β : Type} {r : Std.Range} {init : α}
    {step : Nat → α → Id (ForInStep α)} {finish : α → Id β} {P : β → Prop}
    (inv : α → Prop) (h : inv init)
    (hi : ∀ i ∈ r, ∀ a, inv a → inv (step i a).value)
    (ho : ∀ a, inv a → P (finish a)) :
    P (Id.run (forIn r init step >>= finish)) := by
  rw [Std.Range.forIn_eq_forIn_range']
  apply ho
  have stepInv : ∀ i ∈ List.range' r.start r.size r.step, ∀ a, inv a → inv (step i a).value :=
    fun i hi' => hi i (Std.Range.mem_of_mem_range' hi')
  generalize List.range' _ _ _ = xs at stepInv ⊢
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact h
  | cons i is ih =>
    rw [List.forIn_cons, Id.bind_eq]
    have hh := stepInv i (by simp) init h
    cases e : step i init with
    | done a => rw [e] at hh; exact hh
    | yield a =>
      rw [e] at hh
      exact ih hh (fun j hj => stepInv j (by simp [hj]))

private abbrev ParagraphState := MProd (Option (Option Block × Nat × Refs))
  (MProd Refs (MProd (Array String) Nat))

private def bounds (pos size : Nat) (st : ParagraphState) : Prop :=
  (pos < st.snd.snd.snd ∧ st.snd.snd.snd ≤ size) ∧
  ∀ x, st.fst = some x → pos < x.2.1 ∧ x.2.1 ≤ size

theorem paragraph_progress (src : Source) (path : Path) (pos : Nat) (first : Line)
    (env : Refs) (hpos : pos < src.size) :
    pos < (paragraph src path pos first env).2.1 ∧
    (paragraph src path pos first env).2.1 ≤ src.size := by
  unfold paragraph
  apply range_with_index
    (P := fun res : Option Block × Nat × Refs => pos < res.2.1 ∧ res.2.1 ≤ src.size)
    (bounds pos src.size)
  · exact ⟨⟨Nat.lt_succ_self _, hpos⟩, by simp⟩
  · intro i hi a ha
    have lo : pos + 1 ≤ i := hi.1
    have up : i < src.size := hi.2.1
    have here : pos < i + 1 ∧ i + 1 ≤ src.size := by omega
    simp only [Id.bind_eq, Id.pure_eq]
    split
    · split
      · refine ⟨ha.1, ?_⟩
        intro x e
        cases e
        exact here
      · exact ⟨here, by simp⟩
    · exact ⟨here, by simp⟩
    · exact ⟨ha.1, by simp⟩
  · intro a ha
    simp only [Id.bind_eq, Id.pure_eq]
    split
    · exact ha.1
    · exact ha.2 _ (by assumption)

end CM.BlockGrammar
