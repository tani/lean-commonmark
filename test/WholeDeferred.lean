import CM.Whole.Deferred
import Lean.Data.Json

/-!
Exercise the event extraction and deferred payload interpreter against the
original total tree parser, the literal HTML in every official example,
and deliberately false claims about reference presence.
-/
open CM CM.Whole CM.Whole.Deferred

private def check (s : String) (html : Option String) : IO (Nat × Nat) := do
  let m := witness s
  let w := events m s
  unless policy.check w do throw (IO.userError s!"rejected valid event tape for {repr s}")
  let actual := finish m s
  unless actual == CM.parse s do throw (IO.userError s!"deferred AST mismatch for {repr s}")
  if let some expected := html then
    unless Html.render actual == expected do throw (IO.userError s!"deferred HTML mismatch for {repr s}")
  let mut questions := 0
  let mut definitions := 0
  for t in w do
    match t with
    | .define .. => definitions := definitions + 1
    | .query .. => questions := questions + 1
    | .plain => throw (IO.userError "unexpected plain event")
  if questions > 0 then
    let flipped : Presence := fun k => if (m k).isSome then none else some ()
    if policy.check (events flipped s) then
      throw (IO.userError s!"accepted inverted answers for {repr s}")
  return (definitions,questions)

private def cases : List (String × Nat × Nat) := [
  ("[x] [x] [x]\n\n[x]: /dest\n",1,3),
  ("[X]: /first\n[x]: /second\n\n[x][]",2,1),
  ("[x]: /first\n\n[display][X]",1,1),
  ("[x]: /first\n\n[x][missing]",1,2),
  ("[x]: /first\n\n[x](direct)",1,0),
  ("> [x]: <abc>\n\n[x]",1,1),
  ("- [x]: uri\n\n![alt][x]",1,1),
  ("[x]: uri\n\n[[x]]",1,1),
  ("[Straße]: /a\n\n[STRASSE]",1,1),
  ("[x]: p(()\n\n[x]",0,2),
  ("~~~\n[x]: u\n~~~\n\n[x]",0,1)]

def main : IO Unit := do
  let src ← IO.FS.readFile "test/spec.json"
  let spec ← IO.ofExcept ((Lean.Json.parse src).bind Lean.Json.getArr?)
  unless spec.size == 652 do throw (IO.userError "expected 652 cases")
  let mut requests := 0
  let mut bindings := 0
  let mut negatives := 0
  for json in spec do
    let s ← IO.ofExcept (json.getObjValAs? String "markdown")
    let html ← IO.ofExcept (json.getObjValAs? String "html")
    let (d,q) ← check s (some html)
    requests := requests + q
    bindings := bindings + d
    if q > 0 then negatives := negatives + 1
  for (s,d,q) in cases do
    let actual ← check s none
    unless actual == (d,q) do
      throw (IO.userError s!"wrong event counts {actual} for {repr s}")
  IO.println s!"Deferred references | {spec.size} exact HTML and AST matches, {bindings} definitions, {requests} queries, {negatives} inverted tables rejected, {cases.length} extra cases"
