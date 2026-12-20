import CM.MultiIG
import CM.Whole.Lower
import CM.Ext.Language

/-!
# Single-copy annotations for an unbounded fence family

A fresh start rule delimits any indexed language by two fixed words.
Applying this to the nine-rule grammar for the fence-body test keeps
each source character exactly once. The same finite observation that
gives the lower bound for the full syntax language also applies here.
-/

namespace CM.IG.Frame

variable {N F T : Type} (g : Grammar N F T) (pre post : List T)

def liftForm (rhs : Form N T) : Form (Option N) T := rhs.map (Sum.map some id)

def liftRule : Rule N F T → Rule (Option N) F T
  | .copy x rhs => .copy (some x) (liftForm rhs)
  | .push x y f => .push (some x) (some y) f
  | .pop x f rhs => .pop (some x) f (liftForm rhs)

/-- One additional production. Only the start symbol can emit the frame. -/
def grammar : Grammar (Option N) F T where
  start := none
  rules := .copy none (pre.map Sum.inr ++ .inl (some g.start) :: post.map Sum.inr) ::
    g.rules.map liftRule

private theorem complete {x s w} (d : g.Derives x s w) :
    (grammar g pre post).Derives (some x) s w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => (grammar g pre post).Derives (some x) s w)
    (motive_2 := fun s rhs w _ => (grammar g pre post).Expands s (liftForm rhs) w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro _ _ _ _ mem _ ih
    exact .copy (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := liftRule) mem)) ih
  · intro _ _ _ _ _ mem _ ih
    exact .push (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := liftRule) mem)) ih
  · intro _ _ _ _ _ mem _ ih
    exact .pop (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := liftRule) mem)) ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ ih₁ ih₂; exact .child ih₁ ih₂

private theorem sound {x s w} (d : (grammar g pre post).Derives (some x) s w) :
    g.Derives x s w := by
  suffices h : ∀ y, some x = some y → g.Derives y s w from h x rfl
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => ∀ y, x = some y → g.Derives y s w)
    (motive_2 := fun s rhs w _ => ∀ ts, rhs = liftForm ts → g.Expands s ts w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · rintro _ _ _ _ mem _ ih y rfl
    rcases List.mem_cons.mp mem with contra | mem
    · cases contra
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    cases r <;> simp only [liftRule] at eq <;> cases eq
    exact .copy hr (ih _ rfl)
  · rintro _ _ _ _ _ mem _ ih y rfl
    rcases List.mem_cons.mp mem with contra | mem
    · cases contra
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    cases r <;> simp only [liftRule] at eq <;> cases eq
    exact .push hr (ih _ rfl)
  · rintro _ _ _ _ _ mem _ ih y rfl
    rcases List.mem_cons.mp mem with contra | mem
    · cases contra
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    cases r <;> simp only [liftRule] at eq <;> cases eq
    exact .pop hr (ih _ rfl)
  · intro s ts eq
    cases ts <;> simp [liftForm] at eq
    exact .nil
  · intro t rhs s w _ ih ts eq
    rcases ts with _|⟨a|a,ts⟩ <;> simp [liftForm,Sum.map] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .terminal (ih _ rfl)
  · intro x rhs s u w _ _ ih₁ ih₂ ts eq
    rcases ts with _|⟨a|a,ts⟩ <;> simp [liftForm,Sum.map] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .child (ih₁ _ rfl) (ih₂ _ rfl)

private theorem literals (xs : List T) (rhs : Form N T) (s : List F) (w : List T) :
    g.Expands s (xs.map Sum.inr ++ rhs) w ↔
      ∃ v, w = xs ++ v ∧ g.Expands s rhs v := by
  induction xs generalizing w with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.cons_append]
    constructor
    · intro h
      cases h with
      | terminal h =>
        obtain ⟨v,rfl,hv⟩ := (ih _).mp h
        exact ⟨_,rfl,hv⟩
    · rintro ⟨v,rfl,hv⟩
      exact .terminal ((ih _).mpr ⟨v,rfl,hv⟩)

private theorem only_literals (xs : List T) (s : List F) (w : List T) :
    g.Expands s (xs.map Sum.inr) w ↔ w = xs := by
  rw [← List.append_nil (xs.map Sum.inr),literals]
  constructor
  · rintro ⟨v,rfl,h⟩
    cases h
    exact List.append_nil _
  · rintro rfl
    exact ⟨[],(List.append_nil _).symm,.nil⟩

theorem generates_iff (z : List T) :
    (grammar g pre post).Generates z ↔ ∃ w, g.Generates w ∧ z = pre ++ w ++ post := by
  constructor
  · intro h
    change (grammar g pre post).Derives none [] z at h
    cases h with
    | push mem =>
      rcases List.mem_cons.mp mem with contra | mem
      · cases contra
      obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
      cases r <;> simp [liftRule] at eq
    | copy mem h =>
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        obtain ⟨v,rfl,hv⟩ := (literals _ _ _ _ _).mp h
        cases hv with
        | child hw hs =>
          have suff := (only_literals _ _ _ _).mp hs
          subst post
          exact ⟨_,sound g pre _ hw,(List.append_assoc ..).symm⟩
      · obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
        cases r <;> simp [liftRule] at eq
  · rintro ⟨w,hw,rfl⟩
    rw [List.append_assoc]
    exact .copy List.mem_cons_self ((literals _ _ _ _ _).mpr
      ⟨_,rfl,.child (complete g pre post hw) ((only_literals _ _ _ _).mpr rfl)⟩)

end CM.IG.Frame

namespace CM.Surface.FenceIG
open IG Whole.Lower

variable {T : Type} (pre post : List T)

/-- The opening width and all candidate widths are quantified independently. -/
def language (z : List (Char ⊕ T)) : Prop :=
  ∃ n ms, 3 ≤ n ∧ (∀ m ∈ ms, m < n) ∧
    z = pre.map Sum.inr ++ (Multi.source n ms).map Sum.inl ++ post.map Sum.inr

def grammar : Grammar (Option MultiIG.Sym) Unit (Char ⊕ T) :=
  Frame.grammar (Hom.compile MultiIG.raw (fun c => [.inl c]))
    (pre.map Sum.inr) (post.map Sum.inr)

theorem rule_count : (grammar pre post).rules.length = 10 := rfl

theorem generates_iff (z : List (Char ⊕ T)) :
    (grammar pre post).Generates z ↔ language pre post z := by
  rw [grammar,Frame.generates_iff]
  have emit (xs : Chars) :
      xs.flatMap (fun c => [(Sum.inl c : Char ⊕ T)]) = xs.map Sum.inl := by
    induction xs <;> simp_all
  simp only [Hom.compile_iff,MultiIG.raw_iff,emit]
  constructor
  · rintro ⟨_,⟨_,⟨n,ms,rfl,hn,hb⟩,rfl⟩,rfl⟩
    exact ⟨n,ms,hn,hb,rfl⟩
  · rintro ⟨n,ms,hn,hb,rfl⟩
    exact ⟨_,⟨_,⟨n,ms,rfl,hn,hb⟩,rfl⟩,rfl⟩

theorem indexed : Indexed (language pre post) :=
  ⟨_,_,grammar pre post,generates_iff pre post⟩

private def acceptAll : Observer (Char ⊕ T) Unit :=
  ⟨[()], by simp, (), fun s _ => s, fun _ => True⟩

theorem erase (xs : Chars) :
    ((pre.map Sum.inr ++ xs.map Sum.inl ++ post.map Sum.inr) :
      List (Char ⊕ T)).filterMap Sum.getLeft? = xs := by
  have left (ys : Chars) : (ys.map (Sum.inl : Char → Char ⊕ T)).filterMap Sum.getLeft? = ys := by
    induction ys <;> simp_all
  have right (ts : List T) : (ts.map (Sum.inr : T → Char ⊕ T)).filterMap Sum.getLeft? = [] := by
    induction ts <;> simp_all
  rw [List.filterMap_append,List.filterMap_append,left,right,right,List.nil_append,List.append_nil]

theorem slice_iff (xs : Chars) :
    acceptAll.slice Sum.getLeft? (language pre post) xs ↔ Multi.Raw xs := by
  constructor
  · rintro ⟨_,⟨n,ms,hn,hb,rfl⟩,_,rfl⟩
    rw [erase]
    exact ⟨n,ms,rfl,hn,hb⟩
  · rintro ⟨n,ms,rfl,hn,hb⟩
    exact ⟨_,⟨n,ms,hn,hb,rfl⟩,trivial,erase pre post _⟩

theorem not_mcfl : ¬ MCFL (language pre post) := by
  apply Observer.not_mcfl acceptAll Sum.getLeft?
  intro n ms hn
  rw [slice_iff,Multi.raw_observed,Multi.observed_iff n ms hn]
  exact and_iff_left ⟨n,ms,rfl,hn⟩

theorem not_conventional : ¬ Conventional (language pre post) :=
  fun h => not_mcfl pre post h.mcfl

theorem separation : Indexed (language pre post) ∧ ¬ MCFL (language pre post) :=
  ⟨indexed pre post,not_mcfl pre post⟩

end CM.Surface.FenceIG
