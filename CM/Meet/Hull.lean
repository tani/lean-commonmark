import CM.Meet.Collision

/-!
# Optimal finite intersections at each description budget

For each budget take *all* grammars that preserve the real outputs, without
preassigning responsibilities to roles, packets or references. A fixed
finite intersection is exact iff this sequence eventually stabilizes.
The use of supersets is logical, not an algorithm deciding containment.
-/
namespace CM.Meet
open IG Sync Sync.Choices

def hull (b : Nat) (w : Word) : Prop :=
  Refined.accepts w ∧ ∀ g : Machine Letter, size g ≤ b →
    (∀ xs, g.Generates (annotate xs)) → g.Generates w

theorem hull_covers {b : Nat} {w : Word} (h : language w) : hull b w := by
  refine ⟨Refined.necessary h,fun g _ all => ?_⟩
  obtain ⟨xs,rfl⟩ := h
  exact all xs

theorem hull_mono {i j : Nat} (h : i ≤ j) {w : Word} (a : hull j w) : hull i w :=
  ⟨a.1,fun g le => a.2 g (Nat.le_trans le h)⟩

/-- No infinite conjunction is needed at a fixed budget. -/
theorem hull_finite (b : Nat) : FiniteMeet (hull b) := by
  let ps := supersets language (candidates alphabet b)
  have sub : FiniteMeet (fun w => ∀ p ∈ ps, p w) :=
    ⟨ps,indexed_supersets language (candidates_indexed _ _),fun _ => Iff.rfl⟩
  have eq : hull b = fun w => Refined.accepts w ∧ ∀ p ∈ ps, p w := by
    funext w
    apply propext
    apply and_congr_right
    intro _
    constructor
    · intro H p m
      obtain ⟨q,ok⟩ := mem_supersets.mp m
      obtain ⟨g,hg,rfl⟩ := (candidate_iff _ _ _).mp q
      exact H g hg fun xs => ok _ ⟨xs,rfl⟩
    · intro H g hg all
      apply H g.Generates
      refine mem_supersets.mpr ⟨(candidate_iff _ _ _).mpr ⟨g,hg,rfl⟩,?_⟩
      rintro _ ⟨xs,rfl⟩
      exact all xs
  rw [eq]
  exact Refined.finiteMeet.inter sub

/-- Any finite-meet overapproximation, including one designed later,
is refined at some fixed budget on *all* inputs. -/
theorem optimal {P : Lang Letter} (finite : FiniteMeet P)
    (yes : ∀ xs, P (annotate xs)) :
    ∃ b, ∀ w, hull b w → P w := by
  obtain ⟨ps,indexed,eq⟩ := finite
  obtain ⟨b,bound⟩ := bound_list indexed
  refine ⟨b,fun w h => (eq w).mpr ?_⟩
  intro p m
  obtain ⟨g,le,rfl⟩ := bound _ m
  exact h.2 g le fun xs => (eq _).mp (yes xs) _ m

theorem hull_classification (b : Nat) :
    FiniteMeet (hull b) ∧ ¬ Indexed (hull b) ∧ ¬ Whole.Lower.MCFL (hull b) :=
  ⟨hull_finite b,Sync.lower Prod.fst fullProbe (fun _ h => (Refined.subset h.1).2)
    (fun xs _ => ⟨_,hull_covers ⟨xs,rfl⟩,source_eq xs⟩)⟩

theorem short_words (n : Nat) :
    ∃ b, ∀ w, w.length ≤ n → (hull b w ↔ language w) := by
  obtain ⟨b,h⟩ := optimal (classification n).1 (fun xs => covers ⟨xs,rfl⟩)
  exact ⟨b,fun w le => ⟨fun x => (exact le).mp (h w x),hull_covers⟩⟩

theorem hull_limit (w : Word) : language w ↔ ∀ b, hull b w := by
  obtain ⟨b,h⟩ := short_words w.length
  exact ⟨fun x _ => hull_covers x,fun x => (h w (Nat.le_refl _)).mp (x b)⟩

theorem stabilizes_iff :
    FiniteMeet language ↔ ∃ b, ∀ c, b ≤ c → hull b = hull c := by
  constructor
  · intro h
    obtain ⟨b,all⟩ := optimal h (fun xs => ⟨xs,rfl⟩)
    exact ⟨b,fun c le => funext fun w => propext
      ⟨fun x => hull_covers (all w x),hull_mono le⟩⟩
  · rintro ⟨b,stable⟩
    have eq : language = hull b := by
      funext w
      apply propext
      refine ⟨hull_covers,fun x => (hull_limit w).mpr (fun c => ?_)⟩
      rcases Nat.le_total c b with h|h
      · exact hull_mono h x
      · rwa [← stable c h]
    rw [eq]
    exact hull_finite _

/-- The hull need only be functional under source erasure. -/
theorem unique_iff :
    FiniteMeet language ↔
      ∃ b, ∀ v w, hull b v → hull b w → source v = source w → v = w := by
  constructor
  · intro h
    obtain ⟨b,H⟩ := optimal h (fun xs => ⟨xs,rfl⟩)
    refine ⟨b,fun v w a d e => ?_⟩
    exact ((canonical v).mp (H v a)).trans
      ((congrArg annotate e).trans ((canonical w).mp (H w d)).symm)
  · rintro ⟨b,one⟩
    have eq : language = hull b := by
      funext w
      exact propext ⟨hull_covers,fun h => (canonical w).mpr
        (one _ _ h (hull_covers ⟨_,rfl⟩) (source_eq _).symm)⟩
    rw [eq]
    exact hull_finite _

end CM.Meet
