import CM.MultiFSM

/-!
# Tagging is a sequential transduction

Replace a tilde with a or b depending on whether the machine is still
reading the opener. Emit c for each LF terminating a body row, including
an empty row. Suppress the other letters. Acceptance is exactly the
regular domain of the same nine-state counter as in MultiFSM.
-/

namespace CM.Multi.FSM
open State

def emit : State → Char → Chars
  | start, '~' | one, '~' | two, '~' | opening, '~' => ['a']
  | fresh, '~' | row, '~' => ['b']
  | fresh, '\n' | row, '\n' => ['c']
  | _, _ => []

def output : State → Chars → Chars
  | _, [] => []
  | p, t :: ts => emit p t ++ output (step p t).1 ts

/-- Each transition uses only the current state and the current input symbol.
The output and final state can equivalently be computed in one pass. -/
def Transduces (w v : Chars) : Prop :=
  (counter.run start w).1 = done ∧ output start w = v

private def tailword (ms : List Nat) : Chars :=
  ms.flatMap (fun m => ticks m ++ ['\n']) ++ ['x','\n']

private def bodyTag (ms : List Nat) : Chars :=
  ms.flatMap (fun m => List.replicate m 'b' ++ ['c'])

private theorem row_output (m : Nat) (s : State) (hs : s = row ∨ s = fresh) (w : Chars) :
    output s (ticks m ++ '\n' :: w) =
      List.replicate m 'b' ++ 'c' :: output fresh w := by
  induction m generalizing s with
  | zero => rcases hs with rfl|rfl <;> rfl
  | succ m ih =>
    change output s ('~' :: (ticks m ++ '\n' :: w)) = _
    rw [output,show emit s '~' = ['b'] by rcases hs with rfl|rfl <;> rfl,
      show (step s '~').1 = row by rcases hs with rfl|rfl <;> rfl,
      ih row (.inl rfl)]
    rfl

private theorem rows_output (ms : List Nat) : output fresh (tailword ms) = bodyTag ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have h : tailword (m::ms) = ticks m ++ '\n' :: tailword ms := by
      simp [tailword, List.append_assoc]
    rw [h, row_output m fresh (.inr rfl), ih]
    simp [bodyTag, List.append_assoc]

private theorem opening_output (n : Nat) (ms : List Nat) :
    output opening (source n ms) = tagged n ms := by
  induction n with
  | zero =>
    have h : source 0 ms = '\n' :: tailword ms := by
      simp [source, ticks, tailword]
    rw [h]
    exact rows_output ms
  | succ n ih =>
    change output opening ('~' :: source n ms) = _
    change 'a' :: output opening (source n ms) = 'a' :: tagged n ms
    rw [ih]

theorem output_source (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    output start (source n ms) = tagged n ms := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 3 r]
  change 'a' :: 'a' :: 'a' :: output opening (source r ms) =
         'a' :: 'a' :: 'a' :: tagged r ms
  rw [opening_output]

/-- The graph of the partial transducer, including rejection outside
the regular domain. -/
theorem transduces_iff (w v : Chars) :
    Transduces w v ↔ ∃ n ms, 3 ≤ n ∧ w = source n ms ∧ v = tagged n ms := by
  constructor
  · rintro ⟨hf,rfl⟩
    have result : ∃ a b, counter.run start w = (done,a,b) := by
      cases eq : counter.run start w with
      | mk p ab =>
        rw [eq] at hf
        exact ⟨ab.1,ab.2,congrArg (fun q => (q,ab)) hf⟩
    obtain ⟨a,b,h⟩ := result
    obtain ⟨n,ms,rfl,hn,_,_⟩ := (run_iff w a b).mp h
    exact ⟨n,ms,hn,rfl,output_source n ms hn⟩
  · rintro ⟨n,ms,h,rfl,rfl⟩
    exact ⟨congrArg Prod.fst (run_source n ms h),output_source n ms h⟩

theorem tagged_image (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) (v : Chars) :
    (∃ w, P w ∧ Transduces w v) ↔ Tagged v := by
  constructor
  · rintro ⟨w, hw, tr⟩
    obtain ⟨n,ms,hn,rfl,rfl⟩ := (transduces_iff w v).mp tr
    exact ⟨n,ms,rfl,hn,(law n ms hn).mp hw⟩
  · rintro ⟨n,ms,rfl,hn,b⟩
    exact ⟨source n ms,(law n ms hn).mpr b,(transduces_iff _ _).mpr ⟨n,ms,hn,rfl,rfl⟩⟩

theorem observed_image (v : Chars) :
    (∃ w, Observed w ∧ Transduces w v) ↔ Tagged v := tagged_image Observed observed_iff v

theorem raw_image (v : Chars) :
    (∃ w, Raw w ∧ Transduces w v) ↔ Tagged v := tagged_image Raw raw_iff v

end CM.Multi.FSM
