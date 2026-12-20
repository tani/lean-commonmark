import CM.Conventional
import CM.Counted
import CM.FullParikh
import CM.LiteralIG
import CM.NestedFSM
import CM.RecognizeIG
import CM.PageProof
import CM.ResolveProof
import CM.SpanProof

/-!
# What separates indexed from multiple context-free grammar here?

Each pure grammar describes the intersection of a tree query with a
regular language of literal Markdown strings. The nonmembership statements
also hold for the unrestricted inverse images of the two tree queries.
The nonsemilinearity statement for nested lists uses the *entire* original
character alphabet.
-/

namespace CM.Nested

theorem query_not_conventional : ¬ Multi.Conventional Query :=
  fun h => query_not_mcfl h.mcfl

theorem raw_not_conventional : ¬ Multi.Conventional Raw :=
  fun h => raw_not_mcfl h.mcfl

theorem separation :
    (∀ w, NestedIG.literal.Generates w ↔ Query w ∧ Shape w) ∧
    ¬ Parikh.Semilinear (Parikh.Image NestedIG.literal.Generates) ∧
    ¬ Multi.MCFL NestedIG.literal.Generates ∧
    ¬ Multi.Conventional NestedIG.literal.Generates ∧
    ¬ Multi.Conventional Query := by
  have eq : NestedIG.literal.Generates = Raw :=
    funext fun w => propext (NestedIG.raw_iff w)
  rw [eq]
  exact ⟨raw_query,full_nonsemilinear,raw_not_mcfl,raw_not_conventional,query_not_conventional⟩

end CM.Nested

namespace CM.Multi

theorem separation :
    (∀ w, MultiIG.literal.Generates w ↔ Observed w ∧ ∃ n ms, w = source n ms ∧ 3 ≤ n) ∧
    (∀ v, MultiIG.tagged.Generates v ↔ ∃ w, Observed w ∧ FSM.Transduces w v) ∧
    ¬ Semilinear Image ∧ ¬ Semilinear (FSM.Counted Observed) ∧
    ¬ MCFL MultiIG.literal.Generates ∧ ¬ Conventional Observed := by
  have eq : MultiIG.literal.Generates = Raw :=
    funext fun w => propext (MultiIG.raw_iff w)
  rw [eq]
  exact ⟨raw_observed, fun v => (MultiIG.tagged_iff v).trans (FSM.observed_image v).symm,
    nonsemilinear, FSM.observed_nonsemilinear,raw_not_mcfl,observed_not_conventional⟩

end CM.Multi
