import CM.Meet.Compact
import CM.Meet.Rename
import CM.Meet.Size

/-!
# Local separation with uniformly bounded grammar descriptions

Numeric names and flags suffice even for witnesses whose original name
or flag type was infinite. The size bounds neither derivation height nor
the number of grammars one might try on an input.
-/
namespace CM.Meet
open IG

variable {A : Type} {L : Lang A}
abbrev Machine (A : Type) := Grammar Nat Nat A

/-- One bound suffices for every member of a finite list after renaming. -/
theorem bound_list {ps : List (Lang A)} (ok : ∀ p ∈ ps, Indexed p) :
    ∃ b : Nat, ∀ p ∈ ps, ∃ g : Machine A, size g ≤ b ∧ g.Generates = p := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨g,hg⟩ := indexed_nat (ok p List.mem_cons_self)
    obtain ⟨n,tail⟩ := ih fun q h => ok q (List.mem_cons_of_mem p h)
    refine ⟨max (size g) n,fun q h => ?_⟩
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨g,Nat.le_max_left _ _,funext fun w => propext (hg w)⟩
    · obtain ⟨f,hf,e⟩ := tail q m
      exact ⟨f,Nat.le_trans hf (Nat.le_max_right _ _),e⟩

noncomputable def candidates (d : PEG.Finite.Domain A) (b : Nat) : List (Lang A) :=
  (menu d b).map IG.Grammar.Generates

theorem candidate_iff (d : PEG.Finite.Domain A) (b : Nat) (p : Lang A) :
    p ∈ candidates d b ↔ ∃ g : Machine A, size g ≤ b ∧ g.Generates = p := by
  simp only [candidates,List.mem_map,mem_menu]

theorem candidates_indexed (d : PEG.Finite.Domain A) (b : Nat) :
    ∀ p ∈ candidates d b, Indexed p := by
  intro p hp
  obtain ⟨g,_,rfl⟩ := (candidate_iff _ _ _).mp hp
  exact Indexed.base g

def Separates (L : Lang A) (b : Nat) (w : List A) : Prop :=
  ∃ g : Machine A, size g ≤ b ∧ (∀ u, L u → g.Generates u) ∧ ¬g.Generates w

/-- One grammar per negative instance is sufficient. The grammar may
depend on the negative instance. Its description bound must be uniform. -/
theorem bounded_iff (d : PEG.Finite.Domain A) :
    FiniteMeet L ↔ ∃ b : Nat, ∀ w, ¬ L w → Separates L b w := by
  rw [separate]
  constructor
  · rintro ⟨ps,good,h⟩
    obtain ⟨b,bound⟩ := bound_list good
    refine ⟨b,fun w no => ?_⟩
    obtain ⟨p,m,all,fail⟩ := h w no
    obtain ⟨g,hg,rfl⟩ := bound p m
    exact ⟨g,hg,all,fail⟩
  · rintro ⟨b,sep⟩
    refine ⟨candidates d b,candidates_indexed _ _,fun w no => ?_⟩
    obtain ⟨g,hg,all,fail⟩ := sep w no
    exact ⟨_,(candidate_iff _ _ _).mpr ⟨g,hg,rfl⟩,all,fail⟩

/-- Consistency up to each length only needs a uniform bound per
description. The number of factors can depend on the length. -/
theorem finite_sample_iff (d : PEG.Finite.Domain A) :
    FiniteMeet L ↔ ∃ b : Nat, ∀ n : Nat, ∃ ps : List (Lang A),
      (∀ p ∈ ps, ∃ g : Machine A, size g ≤ b ∧ g.Generates = p) ∧
      ∀ w, w.length ≤ n → (L w ↔ ∀ p ∈ ps, p w) := by
  constructor
  · rintro ⟨ps,h,e⟩
    obtain ⟨b,bound⟩ := bound_list h
    exact ⟨b,fun _ => ⟨ps,bound,fun w _ => e w⟩⟩
  · rintro ⟨b,samples⟩
    refine compact.mpr ⟨candidates d b,candidates_indexed _ _,fun n => ?_⟩
    obtain ⟨ps,h,e⟩ := samples n
    exact ⟨ps,fun p m => (candidate_iff _ _ _).mpr (h p m),e⟩

/-- A single undecided negative exists for every size budget precisely
when no finite intersection is exact. -/
theorem obstruction_iff (d : PEG.Finite.Domain A) :
    ¬ FiniteMeet L ↔ ∀ b : Nat, ∃ w, ¬ L w ∧
      ∀ g : Machine A, size g ≤ b → (∀ u, L u → g.Generates u) → g.Generates w := by
  classical
  simp [bounded_iff d,Separates,Classical.not_forall]

end CM.Meet
