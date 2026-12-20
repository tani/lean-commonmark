import CM.MultiTag
import CM.Nonsemi

/-!
# Nonsemilinearity already survives projection to two counters

Use a fixed zero in the last coordinate to share the definition of a finite
union of linear sets in ℕ³ with the full three-letter Parikh proof.
-/
namespace CM.Multi.FSM

open State

def Counted (P : Chars → Prop) (v : Counts) : Prop :=
  ∃ w, P w ∧ counter.run start w = (done,v.1,v.2.1) ∧ v.2.2 = 0

/-- Exact weights before eliminating the individual row lengths. -/
theorem counted_iff (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) (v : Counts) :
    Counted P v ↔
      ∃ (n : Nat) (ms : List Nat), 3 ≤ n ∧ (∀ m ∈ ms, m < n) ∧ v = (n + ms.length, ms.sum, 0) := by
  obtain ⟨a,b,c⟩ := v
  constructor
  · rintro ⟨w, hw, hr, hz⟩
    obtain ⟨n,ms,rfl,hn,rfl,rfl⟩ := (run_iff w a b).mp hr
    exact ⟨n,ms,hn,(law _ _ hn).mp hw, by simp_all only⟩
  · rintro ⟨n,ms,hn,hm,he⟩
    cases he
    exact ⟨source n ms,(law _ _ hn).mpr hm,run_source n ms hn,rfl⟩

/-- The deterministic counter is exactly the projection (A,B,C) ↦ (A+C,B). -/
theorem counted_image (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) (v : Counts) :
    Counted P v ↔ ∃ n m k, Image (n,m,k) ∧ v = (n+k,m,0) := by
  rw [counted_iff P law]
  constructor
  · rintro ⟨n,ms,hn,hm,hv⟩
    exact ⟨n,ms.sum,ms.length,⟨_,⟨n,ms,rfl,hn,hm⟩,tagged_counts _ _⟩,hv⟩
  · rintro ⟨n,m,k,⟨w,⟨i,ms,rfl,hi,hms⟩,he⟩,hv⟩
    rw [tagged_counts] at he
    cases he
    exact ⟨n,ms,hi,hms,hv⟩

theorem counted_range (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) (a b : Nat) :
    Counted P (a,b,0) ↔ ∃ n, 3 ≤ n ∧ n ≤ a ∧ b ≤ (a-n) * (n-1) := by
  rw [counted_image P law]
  constructor
  · rintro ⟨n,m,k,h,e⟩
    cases e
    obtain ⟨hn,hm⟩ := (image_iff _ _ _).mp h
    exact ⟨n,hn,by omega,by rwa [show n+k-n=k by omega]⟩
  · rintro ⟨n,hn,ha,hb⟩
    exact ⟨n,b,a-n,(image_iff _ _ _).mpr ⟨hn,hb⟩,by rw [Nat.add_sub_of_le ha]⟩

theorem counted_nonsemilinear (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) :
    ¬ Semilinear (Counted P) := by
  intro hs
  have hb : BoundedFibers (Counted P) := by
    intro a c
    obtain ⟨N, bound⟩ := bounded P law a
    refine ⟨N, ?_⟩
    rintro b ⟨w,hp,hr,_⟩
    exact bound b w hp hr
  obtain ⟨K,h⟩ := semilinear_growth hs hb
  apply no_linear P law
  refine ⟨K, ?_⟩
  intro a b w hp hr
  exact h a b 0 ⟨w,hp,hr,rfl⟩

theorem observed_nonsemilinear : ¬ Semilinear (Counted Observed) :=
  counted_nonsemilinear Observed observed_iff

theorem raw_counted_nonsemilinear : ¬ Semilinear (Counted Raw) :=
  counted_nonsemilinear Raw raw_iff

private theorem fg_amgm (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  have h (u v : Nat) (hu : u ≤ v) : 4*(u*v) ≤ (u+v)*(u+v) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d u]
    omega
  rcases Nat.le_total x y with h'|h'
  · exact h x y h'
  · rw [Nat.mul_comm x y,Nat.add_comm x y]
    exact h y x h'

/-- Exact quadratic boundary, after the exceptional small values of the first counter. -/
theorem counted_quadratic (P : Chars → Prop)
    (law : ∀ n ms, 3 ≤ n → (P (source n ms) ↔ ∀ m ∈ ms, m < n)) (a b : Nat) (ha : 4 ≤ a) :
    Counted P (a,b,0) ↔ 4*b ≤ (a-1)*(a-1) := by
  rw [counted_range P law]
  constructor
  · rintro ⟨n,h1,h2,h3⟩
    have h := fg_amgm (a-n) (n-1)
    rw [show a-n+(n-1)=a-1 by omega] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ h3) h
  · intro hb
    let k := a/2
    refine ⟨k+1, by omega, by omega, ?_⟩
    rcases (show a-1 = k+k ∨ a-1 = (k-1)+(k-1)+1 by omega) with hk|hk
    · rw [hk] at hb
      rw [show a-(k+1)=k by omega, Nat.add_sub_cancel]
      simp only [Nat.add_mul,Nat.mul_add] at hb
      omega
    · rw [hk] at hb
      rw [show a-(k+1)=k-1 by omega, Nat.add_sub_cancel]
      have he : (k-1)*k = (k-1)*(k-1) + (k-1) := by
        rw [← Nat.mul_succ, show (k-1).succ=k by omega]
      rw [he]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hb
      omega

end CM.Multi.FSM
