import CM.MultiView
import CM.Counter
import CM.Multi

/-!
# A two-counter observation of the fence language

The state distinguishes the opening line, complete body rows and the
final x. The outputs are additive: opening tildes plus the body row
count, and the number of body tildes. The machine checks *only* the
regular shape; the constraint on body lengths comes from the grammar.
-/

namespace CM.Multi.FSM

inductive State where
  | start | one | two | opening | fresh | row | wantLF | done | dead
  deriving DecidableEq, Repr

open State

def step : State → Char → State × Nat × Nat
  | start, c => if c = '~' then (one,1,0) else (dead,0,0)
  | one, c => if c = '~' then (two,1,0) else (dead,0,0)
  | two, c => if c = '~' then (opening,1,0) else (dead,0,0)
  | opening, c =>
    if c = '~' then (opening,1,0)
    else if c = '\n' then (fresh,0,0)
    else (dead,0,0)
  | fresh, c =>
    if c = '~' then (row,0,1)
    else if c = '\n' then (fresh,1,0)
    else if c = 'x' then (wantLF,0,0)
    else (dead,0,0)
  | row, c =>
    if c = '~' then (row,0,1)
    else if c = '\n' then (fresh,1,0)
    else (dead,0,0)
  | wantLF, c => if c = '\n' then (done,0,0) else (dead,0,0)
  | done, _ | dead, _ => (dead,0,0)

def counter : Counter Char State where
  step := step
  states := [start,one,two,opening,fresh,row,wantLF,done,dead]
  all := by intro q; cases q <;> simp
  cap := 1
  bound := by intro q c; cases q <;> simp only [step] <;> repeat' first | split | decide

private def rows (ms : List Nat) : Chars :=
  ms.flatMap (fun m => ticks m ++ ['\n']) ++ ['x','\n']

private theorem rows_cons (m : Nat) (ms : List Nat) :
    rows (m :: ms) = ticks m ++ '\n' :: rows ms := by
  simp [rows, List.append_assoc]

private theorem source_eq (n : Nat) (ms : List Nat) :
    source n ms = ticks n ++ '\n' :: rows ms := by
  simp [source, rows, List.append_assoc]

private theorem row_run (m : Nat) (s : State) (hs : s = row ∨ s = fresh) (w : Chars) :
    counter.run s (ticks m ++ '\n' :: w) =
      ((counter.run fresh w).1, 1 + (counter.run fresh w).2.1, m + (counter.run fresh w).2.2) := by
  induction m generalizing s with
  | zero => rcases hs with rfl | rfl <;> simp [Counter.run, counter, ticks, step]
  | succ m ih =>
    have h : counter.step s '~' = (row,0,1) := by rcases hs with rfl|rfl <;> rfl
    change counter.run s ('~' :: (ticks m ++ '\n' :: w)) = _
    rw [Counter.run]
    simp only [h, ih row (.inl rfl), Nat.zero_add]
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

private theorem rows_run (ms : List Nat) :
    counter.run fresh (rows ms) = (done, ms.length, ms.sum) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [rows_cons, row_run _ fresh (.inr rfl), ih]; simp [Nat.add_comm]

private theorem opening_run (n : Nat) (ms : List Nat) :
    counter.run opening (source n ms) = (done,n+ms.length,ms.sum) := by
  rw [source_eq]
  induction n with
  | zero =>
    change counter.run opening ('\n' :: rows ms) = _
    rw [Counter.run]
    simp only [show counter.step opening '\n' = (fresh,0,0) by rfl, rows_run, Nat.zero_add]
  | succ n ih =>
    change counter.run opening ('~' :: (ticks n ++ '\n' :: rows ms)) = _
    rw [Counter.run]
    simp only [show counter.step opening '~' = (opening,1,0) by rfl, ih, Nat.zero_add]
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

/-- The output pair is exact for all inputs of the prescribed shape. -/
theorem run_source (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    counter.run start (source n ms) = (done,n+ms.length,ms.sum) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 3 r]
  change counter.run start ('~' :: '~' :: '~' :: source r ms) = _
  simp only [Counter.run, show counter.step start '~' = (one,1,0) by rfl,
    show counter.step one '~' = (two,1,0) by rfl, show counter.step two '~' = (opening,1,0) by rfl,
    opening_run, Nat.zero_add]
  simp only [Prod.mk.injEq]
  exact ⟨trivial, by omega, trivial⟩

private def next (q : State) (c : Char) : State := (step q c).1

private def ends (q : State) (w : Chars) := (counter.run q w).1 = done

private theorem cons (q : State) (c : Char) (w : Chars) :
    ends q (c :: w) ↔ ends (next q c) w := Iff.rfl

private theorem dead_end (w : Chars) : ¬ends dead w := by
  induction w with
  | nil => exact fun h => nomatch h
  | cons c cs ih => exact ih

private theorem done_end {w : Chars} (h : ends done w) : w = [] := by
  cases w with
  | nil => rfl
  | cons c cs => exact False.elim (dead_end cs h)

private theorem need {w : Chars} {q q' : State} (hn : q ≠ done) (c : Char)
    (eq : ∀ x, next q x = if x = c then q' else dead) (h : ends q w) :
    ∃ u, w = c :: u ∧ ends q' u := by
  cases w with
  | nil => exact False.elim (hn h)
  | cons x xs =>
    rw [cons, eq] at h
    split at h
    · rename_i e; exact ⟨xs, by rw [e], h⟩
    · exact False.elim (dead_end xs h)

private theorem rows_shape (w : Chars) :
    (ends fresh w → ∃ ms, w = rows ms) ∧
    (ends row w → ∃ m ms, w = rows (m :: ms)) := by
  induction w with
  | nil => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    by_cases t : x = '~'
    · subst x
      suffices h : ends row xs → ∃ m ms, '~' :: xs = rows (m :: ms) by
        exact ⟨fun hf => by obtain ⟨m,ms,e⟩ := h hf; exact ⟨_,e⟩,h⟩
      intro he
      obtain ⟨m,ms,e⟩ := ih.2 he
      exact ⟨m+1,ms,by rw [e, rows_cons, rows_cons]; rfl⟩
    by_cases l : x = '\n'
    · subst x
      suffices h : ends fresh xs → ∃ m ms, '\n' :: xs = rows (m :: ms) by
        exact ⟨fun hf => by obtain ⟨m,ms,e⟩ := h hf; exact ⟨_,e⟩,h⟩
      intro he
      obtain ⟨ms,e⟩ := ih.1 he
      exact ⟨0,ms,by rw [e, rows_cons]; rfl⟩
    constructor
    · intro h
      by_cases e : x = 'x'
      · subst x
        obtain ⟨u,rfl,h'⟩ := need (q := wantLF) (q' := done) (by decide) '\n'
          (fun c => by simp [next, step]; split <;> rfl) (w := xs) h
        rw [done_end h']
        exact ⟨[],rfl⟩
      · simp [cons, next, step, t,l,e,dead_end] at h
    · intro h; simp [cons, next, step, t,l,dead_end] at h

private theorem opening_shape (w : Chars) (h : ends opening w) :
    ∃ n ms, w = source n ms := by
  induction w with
  | nil => cases h
  | cons x xs ih =>
    by_cases t : x = '~'
    · subst x
      obtain ⟨n,ms,e⟩ := ih h
      exact ⟨n+1,ms,by rw [e,source_eq,source_eq]; rfl⟩
    by_cases l : x = '\n'
    · subst x
      obtain ⟨ms,e⟩ := (rows_shape xs).1 h
      exact ⟨0,ms,by rw [e,source_eq]; rfl⟩
    simp [cons,next,step,t,l,dead_end] at h

theorem run_iff (w : Chars) (a b : Nat) :
    counter.run start w = (done,a,b) ↔
      ∃ n ms, w = source n ms ∧ 3 ≤ n ∧ a = n + ms.length ∧ b = ms.sum := by
  constructor
  · intro h
    have finished : ends start w := congrArg Prod.fst h
    obtain ⟨u,rfl,hu⟩ := need (q' := one) (by decide) '~'
      (fun c => by simp [next,step]; split <;> rfl) finished
    obtain ⟨v,rfl,hv⟩ := need (q' := two) (by decide) '~'
      (fun c => by simp [next,step]; split <;> rfl) hu
    obtain ⟨z,rfl,hz⟩ := need (q' := opening) (by decide) '~'
      (fun c => by simp [next,step]; split <;> rfl) hv
    obtain ⟨n,ms,rfl⟩ := opening_shape z hz
    have eq : '~' :: '~' :: '~' :: source n ms = source (n+3) ms := by
      rw [source_eq,source_eq]; rfl
    rw [eq,run_source _ _ (by omega)] at h
    cases h
    exact ⟨n+3,ms,eq,by omega,rfl,rfl⟩
  · rintro ⟨n,ms,rfl,h,rfl,rfl⟩; exact run_source n ms h

theorem raw_iff (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    Raw (source n ms) ↔ ∀ m ∈ ms, m < n := by
  rw [raw_observed, observed_iff n ms h]
  exact ⟨And.left, fun hb => ⟨hb, n, ms, rfl, h⟩⟩

private theorem sum_le (n : Nat) (ms : List Nat) (h : ∀ m ∈ ms, m < n) :
    ms.sum ≤ n * ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    have hm := h m (by simp)
    rw [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem repeated (k m : Nat) : (List.replicate k m).sum = k * m := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- For a fixed first output a, the second output never exceeds a². -/
theorem bounded (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) :
    ∀ a, ∃ N, ∀ b w, P w → counter.run start w = (done,a,b) → b ≤ N := by
  intro a
  refine ⟨a*a, ?_⟩
  intro b w hw out
  obtain ⟨n, ms, rfl, hn, rfl, rfl⟩ := (run_iff w a b).mp out
  exact Nat.le_trans (sum_le n ms ((law n ms hn).mp hw)) (Nat.mul_le_mul (by omega) (by omega))

/-- The family with n rows, all of maximal permissible length n − 1,
defeats every affine envelope K(a+1). -/
theorem no_linear (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) :
    ¬ ∃ K : Nat, ∀ a b w, P w → counter.run start w = (done,a,b) → b ≤ K * (a + 1) := by
  rintro ⟨K, h⟩
  let n := K + K + 3
  let ms := List.replicate n (K + K + 2)
  have hn : 3 ≤ n := by omega
  have hw : P (source n ms) := by
    apply (law n ms hn).mpr
    intro m hmem
    have eq := (List.mem_replicate.mp hmem).2
    omega
  specialize h _ _ _ hw (run_source n ms hn)
  simp only [ms, repeated, List.length_replicate, n, Nat.add_mul, Nat.mul_add,
    Nat.mul_one, Nat.mul_succ, Nat.succ_mul, Nat.zero_mul, Nat.mul_zero] at h
  omega

end CM.Multi.FSM
