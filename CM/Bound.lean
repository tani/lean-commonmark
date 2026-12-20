import CM.Weight

/-!
# A linear bound from bounded fibers

Treat the two additive weights of a finite-state binary derivation as width
and height. Suppose that at the chosen root the possible heights at each
fixed width are bounded. Then height is bounded by a constant times width
plus a constant. We prove it directly by cutting out contexts that preserve
width and increase height. This avoids assuming a Parikh theorem for MCFG.
-/
namespace CM.Bound
variable {X : Type} {g : System X} {x y z : X} {a b c d : Nat}

private def Fiber (g : System X) (x : X) (a : Nat) : Prop :=
  ∃ n, ∀ b, Derives g x a b → b ≤ n

private def Ctx (g : System X) (x y : X) (d : Nat) : Prop :=
  ∀ i j, Derives g y i j → Derives g x i (j+d)

/-- The states still available for a strict increase in height on the way
back to the root of this same-width segment. -/
private def Budget (g : System X) (x : X) (L : List X) : Prop :=
  ∀ z, z ∈ g.states → ∀ d, Ctx g x z d → z ∈ L

private theorem full (g : System X) (x : X) : Budget g x g.states :=
  fun _ h _ _ => h

private theorem Ctx.join {e : Nat} (u : Ctx g x y d) (v : Ctx g y z e) :
    Ctx g x z (e + d) := by
  intro i j h
  rw [← Nat.add_assoc]
  exact u i _ (v i j h)

private theorem Ctx.down (u : Ctx g x y d) (f : Fiber g x a) :
    Fiber g y a := by
  obtain ⟨n,h⟩ := f
  exact ⟨n, fun b hb => Nat.le_trans (Nat.le_add_right _ d) (h _ (u _ _ hb))⟩

/-- A strictly increasing cycle could be iterated beyond the fiber bound. -/
private theorem no_loop (f : Fiber g x a) (t : Derives g x a b)
    (u : Ctx g x x d) (p : 0 < d) : False := by
  obtain ⟨n,h⟩ := f
  have more (k : Nat) : ∃ j, Derives g x a j ∧ k ≤ j := by
    induction k with
    | zero => exact ⟨b, t, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨j, h₁, h₂⟩ := ih
      exact ⟨j+d, u _ _ h₁, by omega⟩
  obtain ⟨j, hj, gt⟩ := more (n+1)
  exact Nat.not_lt_of_ge (h j hj) gt

private theorem move {L : List X} (budget : Budget g x L)
    (u : Ctx g x y d) : Budget g y L := by
  intro z mz e v
  exact budget z mz (e+d) (u.join v)

/-- A positive increment consumes one state. A neutral increment consumes
nothing, so unary chains of arbitrary depth cause no problem. -/
private theorem descend {L : List X} (budget : Budget g x L)
    (u : Ctx g x y d) (f : Fiber g y a) (t : Derives g y a b)
    (mem : x ∈ g.states) :
    ∃ L', Budget g y L' ∧ L'.length ≤ L.length ∧
      (0 < d → L'.length < L.length) := by
  classical
  have h := move budget u
  by_cases p : 0 < d
  · have mx := budget x mem 0 (fun _ _ d => d)
    have lt : (L.erase x).length < L.length := by
      have := List.length_pos_of_mem mx
      rw [List.length_erase_of_mem mx]
      omega
    refine ⟨L.erase x, ?_, Nat.le_of_lt lt, fun _ => lt⟩
    intro z mz e v
    by_cases eq : z = x
    · subst z
      exact (no_loop f t (v.join u) (by omega)).elim
    · exact (List.mem_erase_of_ne eq).mpr (h z mz e v)
  · exact ⟨L, h, Nat.le_refl _, fun q => False.elim (p q)⟩

private theorem leftCtx (mem : x ∈ g.states) (rule : g.two x y z)
    (right : Derives g z 0 d) : Ctx g x y d :=
  fun _ _ left => .binary mem rule left right

private theorem rightCtx (mem : x ∈ g.states) (rule : g.two x y z)
    (left : Derives g y 0 b) : Ctx g x z b := by
  intro i j right
  simpa [Nat.add_comm b j] using Derives.binary mem rule left right

private theorem leftFiber (mem : x ∈ g.states) (rule : g.two x y z)
    (right : Derives g z c d) (h : Fiber g x (a+c)) : Fiber g y a := by
  obtain ⟨n, le⟩ := h
  exact ⟨n, fun _ t =>
    Nat.le_trans (Nat.le_add_right _ d) (le _ (.binary mem rule t right))⟩

private theorem rightFiber (mem : x ∈ g.states) (rule : g.two x y z)
    (left : Derives g y a b) (h : Fiber g x (a+c)) : Fiber g z c := by
  obtain ⟨n, le⟩ := h
  exact ⟨n, fun _ t =>
    Nat.le_trans (Nat.le_add_left _ b) (le _ (.binary mem rule left t))⟩

private def Z (g : System X) (i : Nat) : Nat := g.cap * 2^i

private theorem rise {i j : Nat} (g : System X) (le : i ≤ j) : Z g i ≤ Z g j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)

private theorem double {i j : Nat} (g : System X) (lt : i < j) :
    Z g i * 2 ≤ Z g j := by
  have h : Z g (i+1) ≤ Z g j := rise g lt
  simpa only [Z, Nat.pow_succ, Nat.mul_assoc] using h

/-- In a zero-width tree each productive binary split halves the available
height bound for both children. -/
private theorem zeroWidth (t : Derives g x a b) (az : a = 0)
    (f : Fiber g x a) {L : List X} (budget : Budget g x L) :
    b ≤ Z g L.length := by
  induction t generalizing L with
  | @leaf x a b mem h =>
    have u := rise g (Nat.zero_le L.length)
    exact Nat.le_trans (g.base_le _ _ _ h) (by simpa [Z] using u)
  | unary mem rule _ ih =>
    have ctx : Ctx g _ _ 0 := fun _ _ t => .unary mem rule t
    exact ih az (ctx.down f) (move budget ctx)
  | @binary x y z a b c d mem rule left right ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp az
    have f₁ := leftFiber mem rule right f
    have f₂ := rightFiber mem rule left f
    obtain ⟨L₁, h₁, le₁, lt₁⟩ := descend budget (leftCtx mem rule right) f₁ left mem
    obtain ⟨L₂, h₂, le₂, lt₂⟩ := descend budget (rightCtx mem rule left) f₂ right mem
    have bnd₁ := ih₁ rfl f₁ h₁
    have bnd₂ := ih₂ rfl f₂ h₂
    by_cases h : 0 < b
    · by_cases k : 0 < d
      · have := double g (lt₁ k)
        have := double g (lt₂ h)
        omega
      · have := rise g le₁
        omega
    · have := rise g le₂
      omega

private def credit (g : System X) (L : List X) :=
  (L.length + 1) * Z g g.states.length

private def slope (g : System X) := 2 * credit g g.states

private theorem spend {L L' : List X} (le : L'.length ≤ L.length)
    (lt : 0 < d → L'.length < L.length) (h : d ≤ Z g g.states.length) :
    credit g L' + d ≤ credit g L := by
  unfold credit
  by_cases p : 0 < d
  · have h' := Nat.mul_le_mul_right (Z g g.states.length) (Nat.succ_le_succ (lt p))
    rw [Nat.succ_mul (L'.length+1)] at h'
    exact Nat.le_trans (Nat.add_le_add_left h _) h'
  · rw [Nat.eq_zero_of_not_pos p, Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)

/-- For positive width the height bound has two parts. A fork where both
widths are positive pays for two fresh budgets. With only one positive
width the other child costs at most one credit unit. -/
private theorem positive (t : Derives g x a b) (pos : 0 < a) (f : Fiber g x a)
    {L : List X} (budget : Budget g x L) :
    b + slope g ≤ slope g * a + credit g L := by
  induction t generalizing L with
  | @leaf x a b _ h =>
    have cap : g.cap ≤ Z g g.states.length := by
      simpa [Z] using rise g (Nat.zero_le g.states.length)
    have bc := Nat.le_trans (g.base_le _ _ _ h) cap
    have slope_le : slope g ≤ slope g * a := by
      simpa using Nat.mul_le_mul_left (slope g) pos
    unfold credit
    rw [Nat.succ_mul]
    omega
  | unary mem rule _ ih =>
    have ctx : Ctx g _ _ 0 := fun _ _ t => .unary mem rule t
    exact ih pos (ctx.down f) (move budget ctx)
  | @binary x y z a b c d mem rule left right ih₁ ih₂ =>
    have f₁ := leftFiber mem rule right f
    have f₂ := rightFiber mem rule left f
    rw [Nat.mul_add]
    by_cases a0 : a = 0
    · subst a
      obtain ⟨_, h₂, le, lt⟩ := descend budget (rightCtx mem rule left) f₂ right mem
      have zle := zeroWidth left rfl f₁ (full g y)
      have pay := spend le lt zle
      have := ih₂ (by omega) f₂ h₂
      omega
    · by_cases c0 : c = 0
      · subst c
        obtain ⟨_, h₁, le, lt⟩ := descend budget (leftCtx mem rule right) f₁ left mem
        have zle := zeroWidth right rfl f₂ (full g z)
        have pay := spend le lt zle
        have := ih₁ (by omega) f₁ h₁
        omega
      · have h₁ := ih₁ (by omega) f₁ (full g y)
        have h₂ := ih₂ (by omega) f₂ (full g z)
        have : slope g = 2 * credit g g.states := rfl
        omega

theorem bounded (g : System X) (x : X)
    (h : ∀ a, ∃ n, ∀ b, Derives g x a b → b ≤ n) :
    ∃ K, ∀ a b, Derives g x a b → b ≤ K*(a+1) := by
  refine ⟨slope g, ?_⟩
  intro a b t
  rw [Nat.mul_succ]
  have : slope g = 2 * credit g g.states := rfl
  by_cases hz : a = 0
  · have le := zeroWidth t hz (h a) (full g x)
    have : Z g g.states.length ≤ credit g g.states := by
      unfold credit
      rw [Nat.succ_mul]
      omega
    omega
  · have le := positive t (by omega) (h a) (full g x)
    omega

end CM.Bound
