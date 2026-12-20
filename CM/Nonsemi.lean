import CM.Multi

namespace CM.Multi

/-!
A finite-fiber criterion for nonsemilinearity, proved over ℕ³. If each
fiber over the first and third coordinates is bounded, there can be no
nonzero vertical period. Each period must then spend at least one unit of
the first or third coordinate to increase the second. Finite generation
gives a uniform bound on this exchange rate.
-/

abbrev Counts := Nat × Nat × Nat

/-- A base with a finite set of periods. Repetition and order in the list
do not affect the set it describes. -/
structure Linear where
  base : Counts
  periods : List Counts

/-- Start at the base. Each step adds any one period, any number of times. -/
inductive Linear.Mem (c : Linear) : Counts → Prop where
  | base : Mem c c.base
  | add {x y z a b d : Nat} :
      Mem c (x,y,z) → (a,b,d) ∈ c.periods → Mem c (x+a,y+b,z+d)

/-- A finite union of translates of finitely generated additive monoids. -/
def Semilinear (S : Counts → Prop) : Prop :=
  ∃ cells : List Linear, ∀ v, S v ↔ ∃ c ∈ cells, c.Mem v

def BoundedFibers (S : Counts → Prop) : Prop :=
  ∀ x z, ∃ M, ∀ y, S (x,y,z) → y ≤ M

private theorem mem_le_sum {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · specialize ih h
      omega

private theorem no_vertical {S : Counts → Prop} (finite : BoundedFibers S)
    {c : Linear} (inc : ∀ v, c.Mem v → S v)
    {b : Nat} (hp : (0,b,0) ∈ c.periods) : b = 0 := by
  obtain ⟨x,y,z,e⟩ : ∃ x y z, c.base = (x,y,z) := ⟨_,_,_,rfl⟩
  have ray (n : Nat) : c.Mem (x, y + n*b, z) := by
    induction n with
    | zero => simpa [e] using Linear.Mem.base (c := c)
    | succ n ih => simpa [Nat.succ_mul, Nat.add_assoc] using ih.add hp
  obtain ⟨M,h⟩ := finite x z
  specialize h _ (inc _ (ray (M+1)))
  by_cases hb : 0 < b
  · have := Nat.le_mul_of_pos_right (M+1) hb
    omega
  · omega

private def rate (c : Linear) : Nat :=
  c.base.2.1 + (c.periods.map (fun p => p.2.1)).sum

private theorem local_rate {S : Counts → Prop} (finite : BoundedFibers S)
    {c : Linear} (inc : ∀ v, c.Mem v → S v)
    {v : Counts} (h : c.Mem v) :
    v.2.1 ≤ rate c * (v.1 + v.2.2 + 1) := by
  induction h with
  | base =>
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold rate
    omega
  | @add x y z a b d _ hp ih =>
    have step : b ≤ rate c * (a+d) := by
      by_cases hzero : a+d = 0
      · obtain ⟨rfl,rfl⟩ : a = 0 ∧ d = 0 := by omega
        rw [no_vertical finite inc hp]
        exact Nat.zero_le _
      · apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < a+d by omega))
        have hm := mem_le_sum (fun p => p.2.1) hp
        unfold rate
        exact Nat.le_trans hm (Nat.le_add_left _ _)
    dsimp only at ih ⊢
    rw [show x+a+(z+d)+1 = x+z+1+(a+d) by omega, Nat.mul_add]
    exact Nat.add_le_add ih step

theorem semilinear_growth {S : Counts → Prop}
    (semi : Semilinear S) (finite : BoundedFibers S) :
    ∃ K, ∀ x y z, S (x,y,z) → y ≤ K * (x+z+1) := by
  obtain ⟨cells, eq⟩ := semi
  refine ⟨(cells.map rate).sum, ?_⟩
  intro x y z hs
  obtain ⟨c, hc, h⟩ := (eq _).mp hs
  have inc : ∀ v, c.Mem v → S v := fun v hv => (eq _).mpr ⟨c, hc, hv⟩
  exact Nat.le_trans (local_rate finite inc h) (Nat.mul_le_mul_right _ (mem_le_sum rate hc))


private theorem total_bound (n : Nat) (ms : List Nat) (h : ∀ m ∈ ms, m < n) :
    ms.sum ≤ ms.length * (n-1) := by
  induction ms with
  | nil => simp
  | cons a ms ih =>
    specialize ih (fun m hm => h m (List.mem_cons_of_mem a hm))
    have ha := h a (by simp)
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem realize {n k M : Nat} (hn : 3 ≤ n) (h : M ≤ k*(n-1)) :
    ∃ ms : List Nat, ms.length = k ∧ ms.sum = M ∧ ∀ m ∈ ms, m < n := by
  induction k generalizing M with
  | zero =>
    rw [Nat.zero_mul] at h
    exact ⟨[], rfl, Nat.eq_zero_of_le_zero h |>.symm, by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    let a := min M (n-1)
    obtain ⟨ms, hl, hs, hb⟩ := ih (M := M-a) (by unfold a; omega)
    refine ⟨a :: ms, by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons,hs]
      unfold a
      omega
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · unfold a; omega
      · exact hb m hm

theorem exceeds_rate (K : Nat) :
    ∃ n k M : Nat, 3 ≤ n ∧ M ≤ k * (n-1) ∧ K * (n+k+1) < M := by
  let n := K + K + 3
  have hn : K < n := by unfold n; omega
  have hn' : n-1 = K+K+2 := by unfold n; omega
  refine ⟨n,n,n*(n-1),by omega,Nat.le_refl _,?_⟩
  rw [hn',Nat.mul_add n (K+K),Nat.mul_add n K,Nat.mul_add K (n+n),Nat.mul_add K n,Nat.mul_comm K n]
  omega


/-- The tagged alphabet has exactly three letters. -/
def parikh (w : Chars) : Counts := (w.count 'a', w.count 'b', w.count 'c')

def Image (v : Counts) : Prop := ∃ w, Tagged w ∧ parikh w = v

private theorem row_counts (ms : List Nat) :
    parikh (ms.flatMap (fun m => List.replicate m 'b' ++ ['c'])) =
    (0, ms.sum, ms.length) := by
  induction ms with
  | nil => simp [parikh]
  | cons m ms ih =>
    simp [parikh, List.count_replicate] at ih
    simp [parikh, List.count_replicate, ih.1, ih.2.1, ih.2.2, Nat.add_comm]

theorem tagged_counts (n : Nat) (ms : List Nat) :
    parikh (tagged n ms) = (n, ms.sum, ms.length) := by
  have hr := row_counts ms
  simp [parikh] at hr
  simp [parikh, tagged, List.count_replicate, hr.1, hr.2.1, hr.2.2]

theorem image_iff (n M k : Nat) :
    Image (n,M,k) ↔ 3 ≤ n ∧ M ≤ k * (n-1) := by
  constructor
  · rintro ⟨w, ⟨x,ms,rfl,hx,hms⟩, eq⟩
    rw [tagged_counts] at eq
    cases eq
    exact ⟨hx, total_bound _ ms hms⟩
  · rintro ⟨hn,h⟩
    obtain ⟨ms, rfl, rfl, hb⟩ := realize hn h
    exact ⟨_, ⟨n,ms,rfl,hn,hb⟩, tagged_counts n ms⟩

theorem image_finite : BoundedFibers Image := by
  intro n k
  exact ⟨k * (n-1), fun M h => ((image_iff _ _ _).mp h).2⟩

/-- No linear growth rate bounds the second coordinate uniformly. -/
theorem no_linear_bound (K : Nat) :
    ∃ w : Chars, Tagged w ∧ K*(w.count 'a' + w.count 'c' + 1) < w.count 'b' := by
  obtain ⟨n,k,M,hn,h,lt⟩ := exceeds_rate K
  obtain ⟨w,hw,eq⟩ := (image_iff n M k).mpr ⟨hn,h⟩
  cases eq
  exact ⟨w,hw,lt⟩

theorem nonsemilinear : ¬ Semilinear Image := by
  intro h
  obtain ⟨K, rate⟩ := semilinear_growth h image_finite
  obtain ⟨n,k,M,hn,cap,lt⟩ := exceeds_rate K
  exact Nat.not_le_of_gt lt (rate n M k ((image_iff n M k).mpr ⟨hn,cap⟩))

/-! A control result. Counting the literal source symbols loses the
distinction between the opener and body tildes. The raw image is linear.
Only the tagged image provides the desired semilinearity obstruction. -/

def rawParikh (w : Chars) : Counts := (w.count '~', w.count '\n', w.count 'x')

def RawImage (v : Counts) : Prop := ∃ w, Raw w ∧ rawParikh w = v

theorem source_counts (n : Nat) (ms : List Nat) :
    rawParikh (source n ms) = (n + ms.sum, ms.length + 2, 1) := by
  have hr : rawParikh (ms.flatMap (fun m => ticks m ++ ['\n'])) =
      (ms.sum, ms.length, 0) := by
    induction ms with
    | nil => simp [rawParikh]
    | cons m ms ih =>
      simp [rawParikh,ticks] at ih
      simp [rawParikh, List.count_replicate, ih.1, ih.2.1, ih.2.2, Nat.add_comm, ticks]
      all_goals omega
  simp [rawParikh, ticks] at hr
  simp [source, rawParikh, ticks, List.count_replicate, hr.1, hr.2.1, hr.2.2]

theorem raw_image_iff (x y z : Nat) :
    RawImage (x,y,z) ↔ 3 ≤ x ∧ 2 ≤ y ∧ z = 1 := by
  constructor
  · rintro ⟨w, ⟨n,ms,rfl,hn,_⟩, eq⟩
    rw [source_counts] at eq
    cases eq
    omega
  · rintro ⟨hx,hy,rfl⟩
    refine ⟨_, ⟨x, List.replicate (y-2) 0, rfl, hx, ?_⟩, ?_⟩
    · intro m hm
      have := (List.mem_replicate.mp hm).2
      omega
    · rw [source_counts]
      have zero (k : Nat) : (List.replicate k (0 : Nat)).sum = 0 := by
        induction k <;> simp_all [List.replicate_succ]
      simp [zero, Nat.sub_add_cancel hy]

private def rawCell : Linear := ⟨(3,2,1),[(1,0,0),(0,1,0)]⟩

private theorem raw_base (x y : Nat) : rawCell.Mem (3+x,2+y,1) := by
  induction y with
  | zero =>
    induction x with
    | zero => exact .base
    | succ x ih =>
      have := ih.add (show (1,0,0) ∈ rawCell.periods from by simp [rawCell])
      exact this
  | succ y ih =>
    have := ih.add (show (0,1,0) ∈ rawCell.periods from by simp [rawCell])
    exact this

private theorem raw_cell_mem {v : Counts} (h : rawCell.Mem v) :
    3 ≤ v.1 ∧ 2 ≤ v.2.1 ∧ v.2.2 = 1 := by
  induction h with
  | base => decide
  | @add x y z a b d _ hp ih =>
    have hd : d = 0 := by
      have hh : (a,b,d) = (1,0,0) ∨ (a,b,d) = (0,1,0) := List.mem_cons.mp hp |>.imp_right List.mem_singleton.mp
      rcases hh with h | h <;> exact (congrArg (fun p => p.2.2) h)
    exact ⟨Nat.le_trans ih.1 (Nat.le_add_right _ _), Nat.le_trans ih.2.1 (Nat.le_add_right _ _), by dsimp only; rw [hd, Nat.add_zero]; exact ih.2.2⟩

theorem raw_semilinear : Semilinear RawImage := by
  refine ⟨[rawCell], ?_⟩
  rintro ⟨x,y,z⟩
  rw [raw_image_iff]
  constructor
  · rintro ⟨hx,hy,rfl⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hy
    exact ⟨rawCell, by simp, raw_base a b⟩
  · rintro ⟨c,hc,h⟩
    rw [List.mem_singleton.mp hc] at h
    exact raw_cell_mem h

end CM.Multi
