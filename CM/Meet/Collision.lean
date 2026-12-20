import CM.Meet.Ambiguity
import CM.Meet.Limit
import CM.Meet.Uniform

/-!
# One remaining condition for the full graph

A collision consists of different words that pass the existing three
checks and have the same source. An additional grammar can depend on the
pair. It only has to preserve the canonical words up to the pair's length
and must reject at least one of the two. The uniform bound on description
size is essential.
-/
namespace CM.Meet
open IG Sync Sync.Choices

def Collision (v w : Word) : Prop :=
  Refined.accepts v ∧ Refined.accepts w ∧ source v = source w ∧ v ≠ w

def Consistent (n : Nat) (g : Machine Letter) : Prop :=
  ∀ xs : Chars, xs.length ≤ n → g.Generates (annotate xs)

def Split (b : Nat) (v w : Word) : Prop :=
  ∃ g : Machine Letter, size g ≤ b ∧ Consistent w.length g ∧
    ¬ (g.Generates v ∧ g.Generates w)

theorem Collision.incorrect {v w : Word} (h : Collision v w) :
    ¬ language v ∨ ¬ language w := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hv hw
  have ev := (canonical v).mp (Classical.byContradiction hv)
  rw [h.2.2.1,← (canonical w).mp hw] at ev
  exact h.2.2.2 ev

theorem Collision.outside {v w : Word} (h : Collision v w) : ¬ Good (source w) := by
  intro yes
  have exactness := (exact_fiber _).mpr yes
  exact h.incorrect.elim (fun no => no (exactness v h.2.2.1 h.1))
    (fun no => no (exactness w rfl h.2.1))

theorem Collision.of_error {w : Word} (a : Refined.accepts w) (no : ¬ language w) :
    Collision (annotate (source w)) w :=
  ⟨Refined.necessary ⟨_,rfl⟩,a,source_eq _,fun e => no ⟨_,e.symm⟩⟩

private theorem consistent_of {b : Nat} {v w : Word} (h : Collision v w)
    (sep : ∀ u, ¬ language u → Separates language b u) : Split b v w := by
  rcases h.incorrect with no|no
  · obtain ⟨g,hg,yes,bad⟩ := sep v no
    exact ⟨g,hg,fun xs _ => yes _ ⟨xs,rfl⟩,fun both => bad both.1⟩
  · obtain ⟨g,hg,yes,bad⟩ := sep w no
    exact ⟨g,hg,fun xs _ => yes _ ⟨xs,rfl⟩,fun both => bad both.2⟩

/-- Every individual collision can be removed, even by a regular test.
There is no uniform size guarantee here. -/
theorem pointwise {v w : Word} (h : Collision v w) : ∃ b, Split b v w := by
  obtain ⟨g,eq⟩ := indexed_nat (Indexed.regularTest alphabet (guard w.length))
  refine ⟨size g,g,Nat.le_refl _,fun xs _ => (eq _).mpr
    ((guard_iff _ _).mpr fun _ => ⟨xs,rfl⟩),?_⟩
  have e : v.length = w.length := by simpa [source] using congrArg List.length h.2.2.1
  rintro ⟨a,b⟩
  exact h.incorrect.elim
    (fun no => no (((guard_iff _ _).mp ((eq v).mp a)) (Nat.le_of_eq e)))
    (fun no => no (((guard_iff _ _).mp ((eq w).mp b)) (Nat.le_refl _)))

/-- This condition uses finite positive samples only. The two candidate
words in the pair need not be labelled as correct or incorrect. -/
def Uniform : Prop :=
  ∃ b : Nat, ∀ v w, Collision v w → Split b v w

/-- Once the grammar size is bounded, a single finite length threshold
certifies preservation of every positive example for any of the grammars. -/
theorem cutoff (b : Nat) :
    ∃ n, ∀ g : Machine Letter, size g ≤ b → Consistent n g →
      ∀ u, language u → g.Generates u := by
  obtain ⟨n,all⟩ := positive_cutoff language (candidates alphabet b)
  refine ⟨n,fun g hg h => all _ ((candidate_iff _ _ _).mpr ⟨g,hg,rfl⟩) ?_⟩
  rintro _ e ⟨xs,rfl⟩
  exact h xs (by rwa [length_eq] at e)

/-- The same finite family now works at every length. The small words
are handled by one additional regular test. -/
theorem finite_of_uniform (h : Uniform) : FiniteMeet language := by
  obtain ⟨b,split⟩ := h
  obtain ⟨n,upgrade⟩ := cutoff b
  let ps := supersets language (candidates alphabet b)
  have tail : FiniteMeet (fun w => ∀ p ∈ ps, p w) :=
    ⟨ps,indexed_supersets language (candidates_indexed _ _),fun _ => Iff.rfl⟩
  have eq : language = fun w => stage n w ∧ ∀ p ∈ ps, p w := by
    funext w
    apply propext
    constructor
    · exact fun l => ⟨covers l,fun _ m => (mem_supersets.mp m).2 w l⟩
    · rintro ⟨acc,ok⟩
      by_cases short : w.length ≤ n
      · exact (exact short).mp acc
      apply Classical.byContradiction
      intro no
      obtain ⟨g,hg,small,bad⟩ :=
        split _ w (Collision.of_error ((stage_iff n w).mp acc).1 no)
      have keeps := upgrade g hg (fun xs le => small xs (Nat.le_trans le (by omega)))
      have mem : g.Generates ∈ ps :=
        mem_supersets.mpr ⟨(candidate_iff _ _ _).mpr ⟨g,hg,rfl⟩,keeps⟩
      exact bad ⟨keeps _ ⟨_,rfl⟩,ok _ mem⟩
  exact eq.symm ▸ (classification n).1.inter tail

theorem finite_iff : FiniteMeet language ↔ Uniform := by
  constructor
  · intro meet
    obtain ⟨b,sep⟩ := (bounded_iff alphabet).mp meet
    exact ⟨b,fun _ _ h => consistent_of h sep⟩
  · exact finite_of_uniform

end CM.Meet
