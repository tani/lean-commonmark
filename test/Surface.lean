import CM.Surface
import Lean.Data.Json

namespace VerifySurface
open CM.Surface

private def document (s html : String) (n : Nat) : IO Unit := do
  let d := parse s
  let w := annotate s.toList
  let some decoded := check w | throw (IO.userError s!"rejected tape {n}")
  unless decoded == d && source w == s.toList && events w == outline d.trees &&
      bindings w == defTrack d do throw (IO.userError s!"wrong tracks {n}")
  unless interpret decoded == CM.parse s && CM.Html.render (interpret decoded) == html do
    throw (IO.userError s!"HTML or AST disagreement {n}")
  if (check (.inr (.inl true) :: w)).isSome ||
      (check (w ++ [.inr (.inr (false,.para))])).isSome then
    throw (IO.userError s!"invalid structural markers accepted {n}")

private def origins : IO Unit := do
  let s := "[x]: p(())\n[x]: ignored\n\n[x] [x](<p(())>) ![y][x]"
  let d := parse s
  unless d.definitions.length == 2 do throw (IO.userError "lost duplicate definition")
  let [.para [.link (.reference "x") _,_,.link (.direct t) _,_,.image (.reference "x") _]] :=
      d.trees | throw (IO.userError s!"wrong provenance {repr d}")
  unless t.url == "p(())" && interpret d == CM.parse s do
    throw (IO.userError "wrong interpretation")
  let t := "[x]: a\n\n[x]"
  let u := "[x]: b\n\n[x]"
  unless (parse t).trees == (parse u).trees && interpret (parse t) != interpret (parse u) do
    throw (IO.userError "reference value influenced syntax")

def run : IO Unit := do
  let s ← IO.FS.readFile "test/spec.json"
  let js ← IO.ofExcept ((Lean.Json.parse s).bind Lean.Json.getArr?)
  unless js.size == 652 do throw (IO.userError "wrong example count")
  for i in [:js.size] do
    let j := js[i]!
    let src ← IO.ofExcept (j.getObjValAs? String "markdown")
    let html ← IO.ofExcept (j.getObjValAs? String "html")
    document src html (i+1)
  origins
  IO.println "Surface | 652 exact ASTs and HTML, 652 roundtrips, 1304 corruptions rejected"
  IO.println "Origins | direct and reference links distinguished, duplicate and changed values checked"

end VerifySurface

def main : IO Unit := VerifySurface.run
