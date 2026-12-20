import CM.Transducer.Literal
import CM.Transducer.Verification

/-!
# CommonMark as a total attributed transduction

The interpreter returns syntax before reference substitution. Two regular
output tests give restrictions on any proposed implementation model.
-/
namespace CM.Transducer
open Whole.Lower

def run (xs : Chars) : Surface.Document := execute (String.mk xs)

theorem correct (xs : Chars) : Translate xs (run xs) :=
  (translate_iff ..).mpr (execute_eq _).symm

theorem grammar_iff (xs : Chars) (d : Surface.Document) :
    Translate xs d ↔ grammar.denote (String.mk xs) = d := by
  rw [grammar_eq, translate_iff]

theorem grammar_semantics (xs : Chars) :
    Surface.interpret (grammar.denote (String.mk xs)) = CM.parse (String.mk xs) ∧
    Html.render (Surface.interpret (grammar.denote (String.mk xs))) = CM.toHtml (String.mk xs) :=
  semantics ((grammar_iff xs _).mpr rfl)

theorem unique (xs : Chars) :
    ∃ d, Translate xs d ∧ ∀ e, Translate xs e → e = d :=
  ⟨run xs,correct xs,fun _ h => functional h (correct xs)⟩

theorem parse_iff (xs : Chars) (t : CM.Document) :
    (∃ d, Translate xs d ∧ Surface.interpret d = t) ↔ CM.Parses (String.mk xs) t := by
  rw [CM.parses_iff]
  constructor
  · rintro ⟨d,h,rfl⟩
    exact (semantics h).1.symm
  · rintro rfl
    exact ⟨_,correct xs,(semantics (correct xs)).1⟩

theorem code_lower : ¬ MCFL (inverse StructureOut singleCode) := by
  let all : Observer Char Unit := ⟨[()],by simp,(),fun _ _ => (),fun _ => True⟩
  apply all.not_mcfl some
  intro n ms hn
  rw [← fence n ms hn]
  simp [Observer.slice,all]

/-- Independently of how the output is serialized, tests of node kinds
on the preorder stream already yield hard inverse languages. -/
theorem inverse_bounds :
    ¬ IG.Indexed (inverse StructureOut allowed) ∧
    ¬ MCFL (inverse StructureOut singleCode) :=
  ⟨emphasis,code_lower⟩

end CM.Transducer
