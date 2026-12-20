import CM.Surface.Protocol

/-!
# Exact characterization of transfer rounds

A round removes one original opener. All temporary openers above the
remaining stock must have been removed when the next round starts, or
when the stack is checked at the end. Hence its two widths coincide.
The zero test uses saturating subtraction, so a width can exceed the
incoming counter. Returning the temporary stock restores that width
in the counter, making successive widths nondecreasing.
-/
namespace CM.Surface.Machine

private def load (n : Nat) := (List.replicate n start).flatten
private def move (k : Nat) := (List.replicate k ([.dec,.push true] : List Op)).flatten
private def back (l : Nat) := (List.replicate l ([.pop true,.inc] : List Op)).flatten
private def rounds (ps : List (Nat × Nat)) := ps.flatMap (fun p => step p.1 p.2)

private theorem plus_one (k : Nat) (x : Bool) :
    List.replicate k x ++ [x] = List.replicate (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, List.replicate_succ (n := k+1)]

private theorem loaded_stack (n : Nat) (s : List Bool) (w : List Op) :
    runStack s (load n ++ w) = runStack (List.replicate n false ++ s) w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e : load (n+1) = .push false :: .inc :: load n := by
      rw [load,List.replicate_succ]; rfl
    rw [e,List.cons_append,List.cons_append,runStack,runStack,ih,
      ← plus_one,List.append_assoc]
    · rfl
    all_goals simp

private theorem loaded_counter (n i : Nat) (w : List Op) :
    runCounter i (load n ++ w) = runCounter (i+n) w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : load (n+1) = .push false :: .inc :: load n := by
      rw [load,List.replicate_succ]; rfl
    rw [e,List.cons_append,List.cons_append,runCounter,runCounter,ih]
    · congr 1; omega
    all_goals simp

private theorem move_stack (k : Nat) (s : List Bool) (w : List Op) :
    runStack s (move k ++ w) = runStack (List.replicate k true ++ s) w := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have e : move (k+1) = .dec :: .push true :: move k := by
      rw [move,List.replicate_succ]; rfl
    rw [e,List.cons_append,List.cons_append,runStack,runStack,ih,
      ← plus_one,List.append_assoc]
    · rfl
    all_goals simp

private theorem move_counter (k i : Nat) (w : List Op) :
    runCounter i (move k ++ w) = runCounter (i-k) w := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have e : move (k+1) = .dec :: .push true :: move k := by
      rw [move,List.replicate_succ]; rfl
    rw [e,List.cons_append,List.cons_append,runCounter,runCounter,ih]
    · congr 1; omega
    all_goals simp

private theorem back_step (l : Nat) : back (l+1) = .pop true :: .inc :: back l := by
  rw [back,List.replicate_succ]; rfl

private theorem back_counter (l i : Nat) (w : List Op) :
    runCounter i (back l ++ w) = runCounter (i+l) w := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [back_step,List.cons_append,List.cons_append,runCounter,runCounter,ih]
    · congr 1; omega
    all_goals simp

private theorem step_eq (k l : Nat) (w : List Op) :
    step k l ++ w = .pop false :: (move k ++ .zero :: (back l ++ w)) := by
  simp [step,move,back]

private theorem round_eq (k l : Nat) (ps : List (Nat × Nat)) :
    rounds ((k,l) :: ps) = step k l ++ rounds ps := rfl

private theorem back_stack (k l n : Nat) (ps : List (Nat × Nat)) :
    runStack (List.replicate k true ++ List.replicate n false)
      (back l ++ rounds ps) = some [] ↔
    k = l ∧ runStack (List.replicate n false) (rounds ps) = some [] := by
  induction l generalizing k with
  | zero =>
    cases k with
    | zero => exact (and_iff_right rfl).symm
    | succ k =>
      rw [List.replicate_succ,List.cons_append]
      change runStack (true :: _) (rounds ps) = some [] ↔ _
      cases ps with
      | nil => simp [rounds,runStack]
      | cons p ps =>
        obtain ⟨a,b⟩ := p
        rw [round_eq,step_eq,runStack]
        simp
  | succ l ih =>
    rw [back_step,List.cons_append,List.cons_append,runStack]
    cases k with
    | zero =>
      cases n with
      | zero => simp
      | succ n => simp [List.replicate_succ]
    | succ k =>
      simp only [List.replicate_succ,List.cons_append,List.head?_cons,↓reduceIte,
        List.tail_cons,runStack,Nat.succ.injEq]
      exact ih k

private theorem step_counter (k l n : Nat) (w : List Op) :
    (runCounter n (step k l ++ w)).isSome = true ↔
      n ≤ k ∧ (runCounter l w).isSome = true := by
  rw [step_eq,runCounter,move_counter,runCounter]
  by_cases h : n ≤ k
  · simp [Nat.sub_eq_zero_of_le h,back_counter,h]
  · simp [show n-k ≠ 0 from by omega,h]
  all_goals simp

/-- The next width is at least the previous one, and both transfers
within a round have equal width. -/
def Ordered (n : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (k,l) :: ps => n ≤ k ∧ k = l ∧ Ordered l ps

private theorem run_iff (ps : List (Nat × Nat)) (stock n : Nat) :
    (runStack (List.replicate stock false) (rounds ps) = some [] ∧
      (runCounter n (rounds ps)).isSome = true) ↔
    ps.length = stock ∧ Ordered n ps := by
  induction ps generalizing stock n with
  | nil =>
    cases stock with
    | zero => exact iff_of_true ⟨rfl,rfl⟩ ⟨rfl,True.intro⟩
    | succ stock => simp [rounds,List.replicate_succ,runStack]
  | cons p ps ih =>
    obtain ⟨k,l⟩ := p
    rw [round_eq,step_counter]
    cases stock with
    | zero =>
      rw [step_eq,runStack]
      simp
    | succ stock =>
      have hs : runStack (List.replicate (stock+1) false) (step k l ++ rounds ps) = some [] ↔
          k = l ∧ runStack (List.replicate stock false) (rounds ps) = some [] := by
        rw [List.replicate_succ,step_eq,runStack]
        simp only [List.head?_cons,↓reduceIte,List.tail_cons,move_stack,runStack]
        exact back_stack k l stock ps
      rw [hs,List.length_cons,Nat.succ.injEq,Ordered]
      have rest := ih stock l
      exact ⟨fun ⟨⟨e,a⟩,b,c⟩ => ⟨(rest.mp ⟨a,c⟩).1,b,e,(rest.mp ⟨a,c⟩).2⟩,
        fun ⟨len,b,e,o⟩ => ⟨⟨e,(rest.mpr ⟨len,o⟩).1⟩,b,(rest.mpr ⟨len,o⟩).2⟩⟩

theorem loop_valid (n : Nat) (pairs : List (Nat × Nat)) :
    Valid (loop n pairs) ↔ pairs.length = n ∧ Ordered n pairs := by
  change (runStack [] (load n ++ rounds pairs) = some [] ∧
      (runCounter 0 (load n ++ rounds pairs)).isSome = true) ↔ _
  rw [loaded_stack,List.append_nil,loaded_counter,Nat.zero_add,run_iff]

theorem Ordered.lower {n : Nat} {pairs : List (Nat × Nat)} (h : Ordered n pairs) :
    ∀ p ∈ pairs, n ≤ p.1 := by
  induction pairs generalizing n with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨k,l⟩ := p
    rw [Ordered] at h
    obtain ⟨le,rfl,h⟩ := h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|ht
    · exact le
    · exact Nat.le_trans le (ih h p ht)

theorem loop_shape {n : Nat} {pairs : List (Nat × Nat)} (h : Valid (loop n pairs)) :
    pairs.length = n ∧ ∀ p ∈ pairs, n ≤ p.1 := by
  obtain ⟨len,o⟩ := (loop_valid n pairs).mp h
  exact ⟨len,o.lower⟩

theorem loop_witness (n : Nat) : Valid (loop n (List.replicate n (n,n))) := by
  rw [loop_valid,List.length_replicate]
  refine ⟨rfl,?_⟩
  suffices ∀ k, Ordered n (List.replicate k (n,n)) from this n
  intro k
  induction k with
  | zero => exact True.intro
  | succ k ih => rw [List.replicate_succ,Ordered]; exact ⟨Nat.le_refl _,rfl,ih⟩

end CM.Surface.Machine
