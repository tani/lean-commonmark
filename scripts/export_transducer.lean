import CM.Transducer.DSL.Export
import CM.Surface.Syntax

set_option maxHeartbeats 0 in
run_cmd do
  CM.Transducer.DSL.Export.save (← Lean.getEnv) ``CM.Surface.parse "CM/Transducer/CommonMark.td"
