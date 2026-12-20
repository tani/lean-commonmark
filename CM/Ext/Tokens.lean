import CM.Ext.Class
import CM.PageIG

/-!
# Applying literal expansion to the two CommonMark terminal projections

These grammars are theoretical witnesses. Neither Unicode enumeration nor
production specialization occurs in the parser. The block witness operates
on the normalized physical lines with a final LF per line. The inline witness
operates on the actual spelling passed to each inline call.
-/

namespace CM.IG.Classes

noncomputable def block : Grammar PageIG.N PageIG.Flag Char :=
  compile PageIG.grammar chars PageIG.tok

noncomputable def inlineGrammar : Grammar SpanIG.Sym SpanIG.Flag Char :=
  compile SpanIG.grammar chars SpanIG.tokenize

theorem block_iff (w : List Char) :
    block.Generates w ↔ PageIG.grammar.Generates (w.map PageIG.tok) :=
  compile_iff PageIG.grammar chars PageIG.tok mem_chars w

theorem inline_iff (w : List Char) :
    inlineGrammar.Generates w ↔ SpanIG.grammar.Generates (w.map SpanIG.tokenize) :=
  compile_iff SpanIG.grammar chars SpanIG.tokenize mem_chars w

def literalTape (src : BlockGrammar.Source) : List Char :=
  src.toList.flatMap (· ++ ['\n'])

theorem map_tape (src : BlockGrammar.Source) :
    (literalTape src).map PageIG.tok = PageIG.tape src := by
  simp only [literalTape,PageIG.tape,List.map_flatMap,List.map_append,List.map_cons,List.map_nil]
  rfl

theorem block_tape (src : BlockGrammar.Source) :
    block.Generates (literalTape src) ↔ PageIG.grammar.Generates (PageIG.tape src) := by
  rw [block_iff,map_tape]

/-- The implication here concerns membership. The bare grammar alone need
not make the same choice between competing analyses as the attributed parser. -/
theorem parse_block {s : String} {d : Document} (h : PageIG.parse s = some d) :
    block.Generates (literalTape (PageIG.source s)) :=
  (block_tape _).mpr (PageIG.parse_sound h)

theorem parse_inline {refs : Refs} {s : String} {xs : List Inline} {n : Nat}
    (h : SpanIG.parse refs s = some (xs,n)) :
    inlineGrammar.Generates s.toList ∧ inlines refs s = xs := by
  obtain ⟨gen,eq⟩ := SpanIG.parse_sound h
  exact ⟨(inline_iff _).mpr gen,eq⟩

end CM.IG.Classes
