import CM.Sync.Meet

/-!
# Finite menus of indexed languages

Each candidate that rejects a member of the target language has a finite
counterexample. A finite menu therefore has a common length beyond which
consistency with positive examples forces containment of the entire target.
The cutoff is existential and requires no bound on derivation lengths.
-/
namespace CM.Meet
open IG

variable {A : Type} {L : Lang A}

/-- Retain every candidate that accepts all positive examples. -/
noncomputable def supersets (L : Lang A) (menu : List (Lang A)) : List (Lang A) := by
  classical
  exact menu.filter (fun p => decide (∀ u, L u → p u))

@[simp] theorem mem_supersets {menu : List (Lang A)} {p : Lang A} :
    p ∈ supersets L menu ↔ p ∈ menu ∧ ∀ u, L u → p u := by
  classical
  simp [supersets]

/-- Each discarded candidate has a positive counterexample of length at
most this common cutoff. The alphabet itself may be infinite. -/
theorem positive_cutoff (L : Lang A) (menu : List (Lang A)) :
    ∃ n : Nat, ∀ p ∈ menu, (∀ u, u.length ≤ n → L u → p u) → ∀ u, L u → p u := by
  induction menu with
  | nil => exact ⟨0,by simp⟩
  | cons p menu ih =>
    obtain ⟨n,tail⟩ := ih
    have head : ∃ m : Nat, (∀ u, u.length ≤ m → L u → p u) → ∀ u, L u → p u := by
      by_cases bad : ∃ u, L u ∧ ¬ p u
      · obtain ⟨u,yes,no⟩ := bad
        exact ⟨u.length,fun h => False.elim (no (h u (Nat.le_refl _) yes))⟩
      · exact ⟨0,fun _ u hu => Classical.byContradiction (fun h => bad ⟨u,hu,h⟩)⟩
    obtain ⟨m,first⟩ := head
    refine ⟨max m n,?_⟩
    intro q hq h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact first fun u hu => h u (Nat.le_trans hu (Nat.le_max_left _ _))
    · exact tail q hq fun u hu => h u (Nat.le_trans hu (Nat.le_max_right _ _))

/-- A fixed menu suffices exactly when its supersets separate each
negative example from the target. -/
theorem supersets_iff (L : Lang A) (menu : List (Lang A)) :
    (∀ w, L w ↔ ∀ p ∈ supersets L menu, p w) ↔
    ∀ w, ¬ L w → ∃ p ∈ menu, (∀ u, L u → p u) ∧ ¬ p w := by
  constructor
  · intro eq w no
    apply Classical.byContradiction
    intro h
    apply no
    apply (eq w).mpr
    intro p hp
    obtain ⟨mem,all⟩ := mem_supersets.mp hp
    exact Classical.byContradiction fun bad => h ⟨p,mem,all,bad⟩
  · intro h w
    constructor
    · exact fun yes p hp => (mem_supersets.mp hp).2 w yes
    · intro all
      apply Classical.byContradiction
      intro no
      obtain ⟨p,mem,good,bad⟩ := h w no
      exact bad (all p (mem_supersets.mpr ⟨mem,good⟩))

/-- Bounded intersections selected from one fixed menu can be replaced
by a single intersection on words of arbitrary length. -/
theorem uniformize (L : Lang A) (menu : List (Lang A))
    (bounded : ∀ n : Nat, ∃ ps : List (Lang A), (∀ p ∈ ps, p ∈ menu) ∧
      ∀ w, w.length ≤ n → (L w ↔ ∀ p ∈ ps, p w)) :
    ∀ w, L w ↔ ∀ p ∈ supersets L menu, p w := by
  obtain ⟨n,cut⟩ := positive_cutoff L menu
  intro w
  constructor
  · exact fun yes p hp => (mem_supersets.mp hp).2 w yes
  · intro all
    obtain ⟨ps,sub,eq⟩ := bounded (max n w.length)
    apply (eq w (Nat.le_max_right _ _)).mpr
    intro p hp
    have mem := sub p hp
    refine all p (mem_supersets.mpr ⟨mem,cut p mem ?_⟩)
    intro u hu yes
    exact (eq u (Nat.le_trans hu (Nat.le_max_left _ _))).mp yes p hp

theorem indexed_supersets (L : Lang A) {menu : List (Lang A)}
    (h : ∀ p ∈ menu, Indexed p) : ∀ p ∈ supersets L menu, Indexed p :=
  fun p hp => h p (mem_supersets.mp hp).1

theorem compact : IG.FiniteMeet L ↔
    ∃ menu : List (IG.Lang A), (∀ p ∈ menu, IG.Indexed p) ∧
      ∀ n : Nat, ∃ ps : List (IG.Lang A), (∀ p ∈ ps, p ∈ menu) ∧
        ∀ w, w.length ≤ n → (L w ↔ ∀ p ∈ ps, p w) := by
  constructor
  · rintro ⟨menu,h,eq⟩
    exact ⟨menu,h,fun _ => ⟨menu,fun _ hp => hp,fun w _ => eq w⟩⟩
  · rintro ⟨menu,h,bounded⟩
    exact ⟨supersets L menu,indexed_supersets L h,uniformize L menu bounded⟩

theorem separate : IG.FiniteMeet L ↔
    ∃ menu : List (IG.Lang A), (∀ p ∈ menu, IG.Indexed p) ∧
      ∀ w, ¬ L w → ∃ p ∈ menu, (∀ u, L u → p u) ∧ ¬ p w := by
  constructor
  · rintro ⟨menu,h,eq⟩
    refine ⟨menu,h,(supersets_iff L menu).mp ?_⟩
    intro w
    constructor
    · exact fun yes p hp => (mem_supersets.mp hp).2 w yes
    · intro all
      exact (eq w).mpr fun p hp =>
        all p (mem_supersets.mpr ⟨hp,fun u hu => (eq u).mp hu p hp⟩)
  · rintro ⟨menu,h,sep⟩
    exact ⟨supersets L menu,indexed_supersets L h,(supersets_iff L menu).mpr sep⟩

end CM.Meet
