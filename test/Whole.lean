import CM.Whole.DirectProof
import CM.Whole.Analysis
import CM.Whole.Sharing
import Lean.Data.Json

/-!
Tests exercise the actual parser, the finite encoding, and two ways of
failing: malformed tapes and structurally valid tapes with the wrong AST.
The Dyck tests inspect every parenthesis word through length nine and
also stress depth independently of the fixed test suite.
-/
namespace WholeChecks
open CM CM.Whole

private def words : Nat → List Chars
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => ['(' :: w,')' :: w]

private def checkCase (w : Chars) : IO Bool := do
  let xs := candidate w
  let d := parse (String.mk xs)
  let tape := encode xs d
  let ok := balancedAt w 0
  unless gate.run tape == ok && d.length == (if ok then 1 else 2) do
    throw (IO.userError s!"incorrect source or shape test on {String.mk w}")
  if ok then
    unless d == Triplicate.doc w && tape.flatMap output == triple w &&
        SharedSlice.restore (SharedSlice.packed w) == some (xs,d) do
      throw (IO.userError s!"wrong target expansion on {String.mk w}")
  else
    if Analysis.check (encode xs (Triplicate.doc w)) then
      throw (IO.userError "claimed triple on invalid input")
  return ok

private def references : IO Unit := do
  let mut yes := 0
  let mut no := 0
  for i in [:10] do
    for w in words i do
      if ← checkCase w then yes := yes+1 else no := no+1
  unless yes == 23 && no == 1000 do
    throw (IO.userError s!"Dyck counts {yes}, {no}")
  let deep := List.replicate 128 '(' ++ List.replicate 128 ')'
  unless ← checkCase deep do throw (IO.userError "unbounded destination")
  if ← checkCase ('(' :: deep) then throw (IO.userError "incomplete destination")
  for s in ["[x]: p(!)\n\n[x] [x] [x]","[x]: p()\n\n[x] [x]",
            " [x]: p\n\n[x] [x] [x]","[x]: p()\n\n[x] [x] [x]\n"] do
    if gate.run (encode s.toList (parse s)) then throw (IO.userError "invalid template")
  IO.println s!"Reference slice | {yes} balanced, {no} unbalanced, depth 128, 4 outside template"

private def direct : IO Unit := do
  let pool := (List.range 4).flatMap words
  let mut total := 0
  let mut hits := 0
  for w in pool do
    for u in pool do
      for v in pool do
        let src := Direct.source w u v
        let actual := Direct.probe.run (Sharing.renderTape src)
        let expected := balancedAt w 0 && u == w && v == w
        unless actual == expected do
          throw (IO.userError s!"value sharing disagrees on {src}")
        if actual then hits := hits + 1
        total := total + 1
  unless total == 3375 && hits == 2 do throw (IO.userError "value sharing counts")
  let deep := List.replicate 128 '(' ++ List.replicate 128 ')'
  unless Direct.probe.run (Sharing.renderTape (Direct.source deep deep deep)) &&
      !Direct.probe.run (Sharing.renderTape (Direct.source deep deep (deep ++ ['(',')']))) do
    throw (IO.userError "value sharing at depth 128")
  IO.println s!"Direct links | {total} independent triples, {hits} matches, depth 128"

private def emph : IO Unit := do
  let marks := String.mk (List.replicate 1001 '*')
  let src := marks ++ "λ" ++ marks
  let items := (InlineGrammar.scan src.length {refs := {},rest := src.toList}).items
  let (actions,result) := Emphasis.run items
  unless result == inlines {} src && actions.count .strong == 500 &&
      actions.count .emph == 1 && actions.count .literal == 1001 do
    throw (IO.userError "large delimiter trace disagrees")
  IO.println "Emphasis | 1001 units on each side, 500 strong and 1 emphasis actions"

def run : IO Unit := do
  let raw ← IO.FS.readFile "test/spec.json"
  let js ← IO.ofExcept ((Lean.Json.parse raw).bind Lean.Json.getArr?)
  unless js.size == 652 do throw (IO.userError "wrong example count")
  let mut n := 0
  for j in js do
    let src ← IO.ofExcept (j.getObjValAs? String "markdown")
    let d := parse src
    let w := encode src.toList d
    if Sharing.read (Sharing.write src.toList d) != some (src.toList,d) then
      throw (IO.userError s!"shared tape mismatch {n+1}")
    if decode w != some (src.toList,d) || !Analysis.check w then
      throw (IO.userError s!"decode error {n+1}")
    if (decode w.dropLast).isSome || (decode (w ++ [.inl 'x'])).isSome then
      throw (IO.userError s!"accepted corrupt tape {n+1}")
    let wrong := encode src.toList (.thematic :: d)
    unless (decode wrong).isSome && !Analysis.check wrong do
      throw (IO.userError s!"wrong syntax passed {n+1}")
    n := n + 1
  IO.println s!"Syntax graph | {n} expanded and {n} shared roundtrips, {2*n} malformed tapes and {n} wrong ASTs rejected"
  references
  direct
  emph

end WholeChecks

def main : IO Unit := WholeChecks.run
