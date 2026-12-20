import CM.Transducer.CommonMark
import CM.Surface.Interpret
import CM.PageIG
import CM.Parser
import Lean.Data.Json

open Lean

structure SpecExample where
  «example» : Nat
  sectionName : String
  markdown : String
  html : String

def readExample (j : Json) : Except String SpecExample := do
  return ⟨← j.getObjValAs? Nat "example", ← j.getObjValAs? String "section",
          ← j.getObjValAs? String "markdown", ← j.getObjValAs? String "html"⟩

def main (args : List String) : IO UInt32 := do
  let path := args.headD "test/spec.json"
  let raw ← IO.FS.readFile path
  let js ← IO.ofExcept ((Json.parse raw).bind Json.getArr?)
  if js.size != 652 then throw (IO.userError "Expected 652 CommonMark 0.31.2 examples")
  let mut failures := 0
  IO.println s!"Indexed grammar tables | {CM.PageIG.grammar.rules.length} block, {CM.SpanIG.grammar.rules.length} inline"
  let mut bn := 0
  let mut ins := 0
  let mut diff := 0
  let mut i := 0
  for j in js do
    let t ← IO.ofExcept (readExample j)
    i := i + 1
    if t.example != i then throw (IO.userError s!"Expected example {i}")
    let doc := CM.Surface.interpret (CM.Transducer.execute t.markdown)
    let actual := CM.Html.render doc
    if actual != t.html then
      IO.println s!"#{i} {t.sectionName}\n  source  {repr t.markdown}\n  expect  {repr t.html}\n  actual  {repr actual}"
      failures := failures + 1
    let some (indexed,b,inl) := CM.PageIG.analyze t.markdown
      | IO.println s!"#{i} {t.sectionName} rejected {repr t.markdown}"
        diff := diff + 1
        continue
    bn := bn + b
    ins := ins + inl
    -- Separate regression comparison. Never used to produce the HTML.
    if doc != CM.parse t.markdown || doc != indexed then
      IO.println s!"#{i} {t.sectionName} AST disagreement"
      diff := diff + 1
  IO.println s!"CommonMark 0.31.2 DSL | {i - failures}/{i} passed, {failures} failed (exact HTML)"
  IO.println s!"Checked productions | {bn} block, {ins} inline | {diff} AST disagreements with indexed or attribute grammar"
  return if failures == 0 && diff == 0 then 0 else 1
