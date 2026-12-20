import CM.Transducer.CommonMark
import Lean.Data.Json

/-! Optional paired benchmark, deliberately outside the build defaults.
Use the same decoded inputs. Compare the documents first, then time the
two syntax producers without JSON, reference resolution or rendering. -/
open CM

@[noinline] def sample (f : String → Surface.Document) (docs : Array String) :
    IO (Nat × Nat) := do
  let begin ← IO.monoNanosNow
  let mut tally := 0
  for _ in [:5] do
    for s in docs do
      let d := f s
      tally := tally + d.trees.length + d.definitions.length
  let finish ← IO.monoNanosNow
  return (finish - begin, tally)

def main : IO Unit := do
  let file ← IO.FS.readFile "test/spec.json"
  let rows ← IO.ofExcept (Lean.Json.parse file >>= Lean.Json.getArr?)
  let docs ← rows.mapM (fun row => IO.ofExcept (row.getObjValAs? String "markdown"))
  unless docs.size == 652 do throw (IO.userError "expected 652 inputs")
  for s in docs do
    unless Transducer.execute s == Surface.parse s do
      throw (IO.userError "syntax difference")
  let old := sample Surface.parse docs
  let new := sample Transducer.execute docs
  discard old
  discard new
  IO.println "pair,original_ns,dsl_ns,nodes_and_bindings"
  for i in [:12] do
    let ((a,x),(b,y)) ← if i % 2 == 0 then do pure (← old,← new)
                        else do
                          let second ← new
                          pure (← old,second)
    unless x == y do throw (IO.userError "count difference")
    IO.println s!"{i},{a},{b},{x}"
