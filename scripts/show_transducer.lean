import CM.Transducer.Verification

/-! Show the checked graph, never the front end used to export it. -/
open CM.Transducer
#print CM.Transducer.grammar
#print CM.Transducer.forest
#print Generated.CM.Whole.References.dispatch
#print Generated.CM.SpanIG.priority
#print Generated.CM.Whole.Deferred.step
#print Generated.CM.Surface.Pending.resolve
#print Generated.CM.Surface.Pending.reduceItem
#check CM.Transducer.grammar_eq
#check CM.Transducer.compiled_eq
