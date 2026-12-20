import CM.Sync.Stage
import CM.IGSearch
import Lean.Data.Json

/-!
Run with `lake env lean --run test/SyncIG.lean`. The bounded searches
exercise the concrete grammar implementations. A failed search alone
excludes only derivations within the budget. The unbounded equivalences
are theorems in CM.Sync.Flag and CM.Sync.Fence.
-/
namespace CM.Sync.IGTest
open Surface.Machine

private abbrev Word := List (Char × Bool)

private def tagged (xs : Chars) (bit : Bool) : Word := xs.map (fun c => (c,bit))

private def check {N F : Type} [DecidableEq N] [DecidableEq F] (name : String)
    (g : IG.Grammar N F (Char × Bool)) (w : Word) (expected : Bool) : IO Unit := do
  let cert := g.search 80 w
  if let some proof := cert then
    unless g.check proof w do
      throw (IO.userError s!"{name} did not replay its certificate on {repr w}")
  unless cert.isSome == expected do
    throw (IO.userError s!"{name} expected acceptance {expected} on {repr w}")

private def checkStage (xs : Chars) (expected : Bool) : IO Unit := do
  unless Stage.status xs == expected && Stage.mark xs == tagged xs expected do
    throw (IO.userError s!"incorrect synchronized status on {repr (String.mk xs)}")

private def ops : List Op := [.push true,.push false,.pop true,.pop false,.inc,.dec,.zero]

private def programs : List (List Op) :=
  [[]] ++ ops.map (·::[]) ++ ops.flatMap fun a => ops.map fun b => [a,b]

private def paragraph (w : List Op) : IO Unit := do
  let xs := program w
  let em := runStack [] w == some []
  let br := (runCounter 0 w).isSome
  let ok := em && br
  unless Templates.isProgram.run xs && !(Templates.isFence.run xs) &&
      plain (CM.parse (String.mk xs)) == ok do
    throw (IO.userError s!"paragraph classification on {repr w}")
  checkStage xs ok
  -- Positive tracks test each grammar's own condition. Both negative
  -- tracks require an actual failure, even when the other stack fails.
  let test (input : Word) (e b : Bool) : IO Unit := do
    check "emphasis" (Paragraph.factor Paragraph.emphasis) input e
    check "brackets" (Paragraph.factor Paragraph.brackets) input b
  test (tagged xs true) em br
  test (tagged xs false) (!ok) (!ok)
  test (tagged (xs.take 1) ok ++ tagged (xs.drop 1) (!ok)) false false

private def fences : List (Nat × List Nat) :=
  [3,4,5,6].flatMap fun n =>
    [[],[0],[n-1],[n],[n+1],[0,n-1],[n,n-1],[0,n],[1,n-1,2]].map (n,·)

private def onlyCode : CM.Document → Bool
  | [.code _ _] => true
  | _ => false

private def fence (n : Nat) (ms : List Nat) : IO Unit := do
  let xs := Multi.source n ms
  let ok := ms.all (· < n)
  unless Templates.isFence.run xs && !(Templates.isProgram.run xs) &&
      onlyCode (CM.parse (String.mk xs)) == ok do
    throw (IO.userError s!"fence classification on {n}, {ms}")
  checkStage xs ok
  for bit in [false,true] do
    check "fence" Fence.grammar (tagged xs bit) (bit == ok)

private def other := ["", "日本語🌍", "# h", "\\.x", "~~~\nx", "```\nx\n", "~~\nx\n"]

def run : IO Unit := do
  for w in programs do paragraph w
  for (n,ms) in fences do fence n ms
  for s in other do
    unless Stage.outside.run s.toList do
      throw (IO.userError s!"unexpected template match on {repr s}")
    checkStage s.toList false
  let file ← IO.FS.readFile "test/spec.json"
  let docs ← IO.ofExcept (Lean.Json.parse file >>= Lean.Json.getArr?)
  unless docs.size == 652 do throw (IO.userError "expected 652 examples")
  for doc in docs do
    let s ← IO.ofExcept (doc.getObjValAs? String "markdown")
    let xs := s.toList
    let expected := if Templates.isProgram.run xs then plain (CM.parse s)
      else if Templates.isFence.run xs then onlyCode (CM.parse s)
      else false
    checkStage xs expected
  IO.println s!"Sync IG | {3*programs.length} paragraph tracks, {2*fences.length} fence tracks"
  IO.println s!"Stage | {programs.length + fences.length} template, {other.length} outside, {docs.size} spec inputs"

end CM.Sync.IGTest

def main : IO Unit := CM.Sync.IGTest.run
