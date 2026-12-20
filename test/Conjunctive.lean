import CM.ConjunctiveMarkdown
import Lean.Data.Json

open CM CM.CIG CM.CIG.Paragraph CM.Surface.Machine

private def ops : List Op :=
  [.push false,.push true,.pop false,.pop true,.inc,.dec,.zero]

private def acceptOps (w : List Op) : Bool :=
  grammar.search (12*w.length + 12) (.call grammar.start) [] w

private def raw (xs : Chars) : Bool :=
  markdown.search (16*xs.length + 24) (.call markdown.start) [] xs

def main : IO Unit := do
  let mut ws := [[]]
  let mut seen := 0
  let mut texts := 0
  for i in [:5] do
    for w in ws do
      let expected := plain (CM.parse (String.mk (program w)))
      unless acceptOps w == expected do throw (IO.userError s!"opcode discrepancy {repr w}")
      seen := seen + 1
      if i ≤ 2 then
        unless raw (program w) == expected do throw (IO.userError s!"literal discrepancy {repr w}")
        texts := texts + 1
    if i < 4 then ws := ws.flatMap fun w => ops.map (· :: w)
  for s in ["","z","abc","\\.x","\\.zz","\\.*a\\.z","\\.[\\.](p)\\.z"] do
    if raw s.toList then throw (IO.userError s!"unexpected acceptance {s}")
  IO.println s!"CIG | {seen} operation sequences, {texts} literal encodings, 7 negative cases"
  let input ← IO.FS.readFile "test/spec.json"
  let cases ← IO.ofExcept ((Lean.Json.parse input).bind Lean.Json.getArr?)
  unless cases.size == 652 do throw (IO.userError "incorrect spec size")
  for doc in cases do
    let s ← IO.ofExcept (doc.getObjValAs? String "markdown")
    let word := Surface.annotate s.toList
    unless Tracks.accept word do throw (IO.userError s!"invalid projections {s}")
    if Tracks.accept (.inr (.inr (false,.para)) :: word) ||
        Tracks.accept (word ++ [.inr (.inl true)]) then
      throw (IO.userError "invalid projection accepted")
  unless Tracks.accept Tracks.spurious && (Surface.check Tracks.spurious).isNone do
    throw (IO.userError "missing strictness witness")
  IO.println "CIG | 652 structural checks, 1304 malformed projections rejected, strictness witness verified"
