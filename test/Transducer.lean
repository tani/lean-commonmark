import CM.Transducer
import Lean.Data.Json

open CM CM.Transducer

def main : IO Unit := do
  let data ← IO.FS.readFile "test/spec.json"
  let docs ← IO.ofExcept (Lean.Json.parse data >>= Lean.Json.getArr?)
  unless docs.size == 652 do throw (IO.userError "spec count")
  for row in docs do
    let s ← IO.ofExcept (row.getObjValAs? String "markdown")
    let expected ← IO.ofExcept (row.getObjValAs? String "html")
    let d := Transducer.run s.toList
    let t := Surface.interpret d
    let tape := Sync.TreeCodec.encode d
    unless t == CM.parse s && Html.render t == expected &&
        Sync.TreeCodec.decode tape == some d &&
        tape.filterMap Sync.TreeCodec.event == Surface.outline d.trees do
      throw (IO.userError s!"translation mismatch {repr s}")
  IO.println "Transducer | 652/652 AST, HTML, independent syntax decode and outline"
  let mut tested := 0
  for n in [1:9] do
    for k in [0:2^n] do
      let u := (List.range n).map fun i => if k.testBit i then 'a' else 'b'
      let xs := Meet.Binary.raw u
      let z := Literal.trace xs
      unless Literal.check.run z && z.flatMap Literal.write == Sync.TreeCodec.encode (Transducer.run xs) &&
          !Literal.check.run (z ++ [none]) && !Literal.check.run (xs.map some) &&
          !Literal.check.run (none :: z) do
        throw (IO.userError "binary action mismatch")
      tested := tested+1
  for n in [31,32,33,512,2048] do
    let xs := Meet.Binary.raw ((List.replicate n ['a','b']).flatten)
    let z := Literal.trace xs
    unless Literal.check.run z && z.flatMap Literal.write == Sync.TreeCodec.encode (Transducer.run xs) do
      throw (IO.userError "long alternating literal")
  for s in ["","~~~\n","~~~\nc","~~~\na\n","~~\nab","~~~\r\nab"] do
    if Literal.check.run (Literal.trace s.toList) then throw (IO.userError "bad literal")
  IO.println s!"Literal | {tested} binary bodies, {3*tested} malformed traces, 5 long alternating bodies, 6 exclusions"
