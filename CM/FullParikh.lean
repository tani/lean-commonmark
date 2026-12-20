import CM.NestedCounts

/-!
# Semilinearity of full Parikh images and coordinate projections

Vectors record counts at every symbol of the alphabet. For a linear set
we project the base and every period. Conversely, every addition of a
projected period can be lifted by choosing one of its original periods.
This gives equality of the projected sets, even when several periods
project to the same triple.
-/

namespace CM.Parikh

structure Linear (α : Type) where
  base : α → Nat
  periods : List (α → Nat)

variable {α : Type}

/-- The additive monoid of periods translated by the base vector. -/
inductive Linear.Mem (c : Linear α) : (α → Nat) → Prop where
  | base : Mem c c.base
  | add {v p : α → Nat} : Mem c v → p ∈ c.periods → Mem c (fun a => v a + p a)

def Semilinear (S : (α → Nat) → Prop) : Prop :=
  ∃ cells : List (Linear α), ∀ v, S v ↔ ∃ c ∈ cells, c.Mem v

/-- The full Parikh image of a language of words over α. -/
def Image [BEq α] (L : List α → Prop) (v : α → Nat) : Prop :=
  ∃ w, L w ∧ (fun a => w.count a) = v

def project (x y z : α) (v : α → Nat) : Multi.Counts := (v x, v y, v z)

def Linear.project (c : Linear α) (x y z : α) : Multi.Linear :=
  ⟨Parikh.project x y z c.base, c.periods.map (Parikh.project x y z)⟩

theorem Linear.project_iff (c : Linear α) (x y z : α) (u : Multi.Counts) :
    (c.project x y z).Mem u ↔ ∃ v, c.Mem v ∧ Parikh.project x y z v = u := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨_, .base, rfl⟩
    | add _ hp ih =>
      obtain ⟨v,hv,ev⟩ := ih
      obtain ⟨p,hp,ep⟩ := List.mem_map.mp hp
      refine ⟨_, hv.add hp, ?_⟩
      simp only [Parikh.project, Prod.mk.injEq] at ev ep
      simp [Parikh.project, ev.1, ev.2.1, ev.2.2, ep.1, ep.2.1, ep.2.2]
  · rintro ⟨v,hv,rfl⟩
    induction hv with
    | base => exact .base
    | add _ hp ih => exact ih.add (List.mem_map_of_mem hp)

theorem Semilinear.project {S : (α → Nat) → Prop} (h : Semilinear S) (x y z : α) :
    Multi.Semilinear (fun u => ∃ v, S v ∧ Parikh.project x y z v = u) := by
  obtain ⟨cells,eq⟩ := h
  refine ⟨cells.map (fun c => c.project x y z), ?_⟩
  intro u
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨c,hc,mem⟩ := (eq v).mp hv
    exact ⟨_, List.mem_map_of_mem hc, (c.project_iff x y z _).mpr ⟨v,mem,rfl⟩⟩
  · rintro ⟨d,hd,mem⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨v,hv,ev⟩ := (c.project_iff x y z u).mp mem
    exact ⟨v,(eq v).mpr ⟨c,hc,hv⟩,ev⟩

end CM.Parikh

namespace CM.Nested

/-- All characters, including the fence, final y and line endings. -/
def FullImage : (Char → Nat) → Prop := Parikh.Image Raw

theorem projected_iff (u : Multi.Counts) :
    (∃ v, FullImage v ∧ Parikh.project '+' ' ' 'x' v = u) ↔ Image u := by
  constructor
  · rintro ⟨v,⟨w,hw,rfl⟩,eq⟩
    exact ⟨w,hw,eq⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,rfl⟩

theorem full_nonsemilinear : ¬ Parikh.Semilinear FullImage := by
  intro h
  obtain ⟨cells,eq⟩ := h.project '+' ' ' 'x'
  exact nonsemilinear ⟨cells, fun u => (projected_iff u).symm.trans (eq u)⟩

end CM.Nested
