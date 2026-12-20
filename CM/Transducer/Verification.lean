import CM.Transducer.CommonMark

/-! Comparison with the reference implementation. Neither the DSL
interpreter nor the parser executables import this module. -/
open Lean CM.Transducer.DSL
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  Elab.Command.liftCoreM do
    for src in [``CM.normalize,``CM.Whole.References.extract,``CM.Surface.presence,``CM.Surface.tree] do
      let exportName := `CM.Transducer.Entry ++ src
      certify (exportName ++ `correct) exportName src
    for (thm,src) in [
        (`CM.Transducer.dispatch_eq,``CM.Whole.References.dispatch),
        (`CM.Transducer.step_eq,``CM.Whole.Deferred.step),
        (`CM.Transducer.resolve_eq,``CM.Surface.Pending.resolve),
        (`CM.Transducer.compiled_eq,``CM.Surface.parse)] do
      let target := `CM.Transducer.Generated ++ src
      certify thm target src

namespace CM.Transducer
open Whole

theorem grammar_eq : grammar.denote = Surface.parse := by
  funext s
  simp only [grammar, forest, Flow.denote, Entry.CM.normalize.correct,
    Entry.CM.Whole.References.extract.correct, Entry.CM.Surface.presence.correct,
    Entry.CM.Surface.tree.correct]
  unfold Surface.parse
  cases References.extract (normalize s)
  rfl

theorem grammar_compiled : grammar.denote = Generated.CM.Surface.parse :=
  grammar_eq.trans compiled_eq.symm

theorem execute_eq (s : String) : execute s = Surface.parse s := by
  rw [native_eq,grammar_eq]

end CM.Transducer
