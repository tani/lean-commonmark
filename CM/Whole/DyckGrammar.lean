import CM.Whole.Dyck

/-!
# Identifying the observed language with the classical one-sided Dyck language

The tree rules are exactly S → ε | '(' S ')' S. They impose neither a
bound on the depth nor a bound on concatenation. Both directions cover
arbitrary character lists, so extra terminal symbols cannot slip through.
-/
namespace CM.Whole

inductive DyckTree : Chars → Prop where
  | nil : DyckTree []
  | node {u v : Chars} : DyckTree u → DyckTree v → DyckTree ('(' :: (u ++ ')' :: v))

theorem DyckTree.cancel {u : Chars} (h : DyckTree u) (v : Chars) (d : Nat) :
    balancedAt (u ++ v) d = balancedAt v d := by
  induction h generalizing v d with
  | nil => rfl
  | node _ _ ihu ihv =>
    rw [List.cons_append,List.append_assoc,List.cons_append,balancedAt,ihu,balancedAt,ihv]

theorem DyckTree.dyck {w : Chars} (h : DyckTree w) : Dyck w := by
  simpa [Dyck,balancedAt] using h.cancel [] 0

theorem DyckTree.parens {w : Chars} (h : DyckTree w) : Parens w := by
  induction h with
  | nil => simp [Parens]
  | node _ _ ihu ihv =>
    intro c hc
    simp only [List.mem_cons,List.mem_append] at hc
    rcases hc with h | h | h | h
    · exact .inl h
    · exact ihu c h
    · exact .inr h
    · exact ihv c h

private theorem valid_first {c : Char} {w : Chars} {d : Nat}
    (h : balancedAt (c :: w) d = true) : c = '(' ∨ c = ')' := by
  by_cases l : c = '('
  · exact .inl l
  by_cases r : c = ')'
  · exact .inr r
  cases d <;> rw [balancedAt] at h <;> first | contradiction | simp_all

/-- Locate the first close that consumes the pending opening bracket. -/
private theorem firstClose (w : Chars) (d : Nat) (h : balancedAt w (d+1) = true) :
    ∃ u v, w = u ++ ')' :: v ∧ DyckTree u ∧ balancedAt v d = true := by
  cases w with
  | nil => simp [balancedAt] at h
  | cons c w =>
    rcases valid_first h with rfl | rfl
    · obtain ⟨u,v,e,hu,hv⟩ := firstClose w (d+1) h
      obtain ⟨a,b,r,ha,hb⟩ := firstClose v d hv
      exact ⟨'(' :: (u ++ ')' :: a), b, by simp [e,r],.node hu ha,hb⟩
    · exact ⟨[],w,rfl,.nil,h⟩
termination_by w.length
decreasing_by all_goals simp_all <;> omega

theorem Dyck.tree {w : Chars} (h : Dyck w) : DyckTree w := by
  cases w with
  | nil => exact .nil
  | cons c w =>
    rcases valid_first h with rfl | rfl
    · obtain ⟨u,v,e,hu,hv⟩ := firstClose w 0 h
      have dv : Dyck v := hv
      have t := Dyck.tree dv
      rw [e]
      exact .node hu t
    · contradiction
termination_by w.length
decreasing_by simp_all <;> omega

theorem Dyck.parens {w : Chars} (h : Dyck w) : Parens w := h.tree.parens

theorem dyck_iff (w : Chars) : Dyck w ↔ DyckTree w := ⟨Dyck.tree,DyckTree.dyck⟩

/-- Running-balance formulation, with an arbitrary initial depth. -/
private def Counts (w : Chars) (d : Nat) : Prop :=
  d + w.count '(' = w.count ')' ∧
    ∀ u : Chars, u <+: w → u.count ')' ≤ d + u.count '('

private theorem counts_cons (c : Char) (w : Chars) (d : Nat) :
    Counts (c :: w) d ↔ d + (c :: w).count '(' = (c :: w).count ')' ∧
      ∀ u : Chars, u <+: w → (c :: u).count ')' ≤ d + (c :: u).count '(' := by
  apply and_congr_right
  intro _
  constructor
  · intro h u hu
    exact h _ (List.cons_prefix_cons.mpr ⟨rfl,hu⟩)
  · intro h u hu
    cases u with
    | nil => simp
    | cons a u =>
      obtain ⟨rfl,p⟩ := List.cons_prefix_cons.mp hu
      exact h _ p

private theorem counts_iff (w : Chars) (hw : Parens w) (d : Nat) :
    balancedAt w d = true ↔ Counts w d := by
  induction w generalizing d with
  | nil => simp [Counts,balancedAt]
  | cons c w ih =>
    have h : Parens w := fun x hx => hw x (List.mem_cons_of_mem c hx)
    rw [counts_cons]
    rcases hw c (List.mem_cons_self ..) with rfl | rfl
    · rw [balancedAt,ih h,Counts]
      simp [List.count_cons, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · cases d with
      | zero =>
        constructor
        · intro h; contradiction
        · intro bad
          have impossible := bad.2 [] List.nil_prefix
          simp [List.count_cons] at impossible
      | succ d =>
        rw [balancedAt,ih h,Counts]
        simp [List.count_cons]
        apply and_congr (by omega)
        exact forall_congr' fun u => forall_congr' fun _ => by omega

theorem dyck_prefix_iff (w : Chars) :
    Dyck w ↔ Parens w ∧ w.count '(' = w.count ')' ∧
      ∀ u : Chars, u <+: w → u.count ')' ≤ u.count '(' := by
  constructor
  · intro h
    exact ⟨h.parens,by simpa [Counts] using (counts_iff w h.parens 0).mp h⟩
  · rintro ⟨hw,h⟩
    exact (counts_iff w hw 0).mpr (by simpa [Counts] using h)

end CM.Whole
