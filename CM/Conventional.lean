import CM.Linearization
import CM.NonMCFL

/-!
# Excluding conventional multiple context-free grammars

The lower bounds apply to grammars written directly as tuples of arbitrary
linear concatenations, including `ε` and deleting rules. The only translation
used here is the proved whole-grammar equivalence in CM.Linearization.
-/
namespace CM.Multi

def Conventional (P : Chars → Prop) : Prop :=
  ∃ g : Linearization.Grammar Char, ∀ w, g.Generates w ↔ P w

theorem Conventional.mcfl {P : Chars → Prop} (h : Conventional P) : MCFL P := by
  obtain ⟨g,e⟩ := h
  exact ⟨g.translate, fun w => (g.translated_iff w).trans (e w)⟩

theorem raw_not_conventional : ¬ Conventional Raw :=
  fun h => raw_not_mcfl h.mcfl

theorem tagged_not_conventional : ¬ Conventional Tagged :=
  fun h => tagged_not_mcfl h.mcfl

theorem observed_not_conventional : ¬ Conventional Observed :=
  fun h => observed_not_mcfl h.mcfl

theorem parser_not_conventional :
    ¬ Conventional (fun w => seesX (CM.parse (String.mk w))) :=
  fun h => parser_not_mcfl h.mcfl

end CM.Multi
