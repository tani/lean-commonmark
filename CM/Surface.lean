import CM.Surface.NonIndexed
import CM.Surface.NonMCFL
import CM.Extensions

/-!
# Single-copy syntax annotations for all CommonMark inputs

`classification` concerns the canonical interleaving of structural events
and the original Unicode scalars. `Faithful.lower_bounds` is stronger: it
applies to any placement of those events with the same projections.

Both negative results are kernel-checked without external mathematical
premises. The indexed-language argument proves the rare-symbol implication
of T. Smith (2017, doi:10.1016/j.ic.2016.11.002) directly for the grammar
type used here. It does not use the triple-copy hypothesis in CM.Whole.
-/
namespace CM.Surface
open Whole.Lower

theorem Faithful.lower_bounds {render : Chars → Word} (h : Faithful render) :
    ¬ IG.Indexed (graph render) ∧ ¬ MCFL (graph render) :=
  ⟨h.not_indexed,h.not_mcfl⟩

theorem classification :
    ¬ IG.Indexed language ∧ ¬ MCFL language ∧ ¬ Conventional language :=
  ⟨not_indexed,not_mcfl,not_conventional⟩

theorem no_program :
    ¬ ∃ p : IG.Program Letter, ∀ w, p.denotes w ↔ language w :=
  fun h => not_indexed ((IG.Program.expressivity language).mp h)

/-- A recovery theorem for *all* serialized words, including malformed
input. This factors validation, reference evaluation, and rendering. -/
theorem checked_result (w : Word) (d : Document) (h : check w = some d) :
    language w ∧ interpret d = CM.parse (String.mk (source w)) ∧
    Html.render (interpret d) = CM.toHtml (String.mk (source w)) := by
  obtain ⟨hw,rfl⟩ := (check_iff w d).mp h
  exact ⟨hw,interpret_parse _,html_eq _⟩

end CM.Surface
