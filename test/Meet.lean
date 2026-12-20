import CM.Meet
import Lean.Data.Json

/-! Exercise the executable guards. No enumeration of the proof-only
grammar menus or Unicode packet alphabet is needed. -/
namespace CM.Meet.Test
open Sync

private def demand (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def official : IO Unit := do
  let file ← IO.FS.readFile "test/spec.json"
  let docs ← IO.ofExcept (Lean.Json.parse file >>= Lean.Json.getArr?)
  demand (docs.size == 652) "wrong example count"
  let mut changes := 0
  for doc in docs do
    let s ← IO.ofExcept (doc.getObjValAs? String "markdown")
    let w := annotate s.toList
    demand ((guard w.length).run w) "correct annotation failed at the cutoff"
    if let (c,r,p)::rest := w then
      let other : Role := if r == .plain then .text else .plain
      let v : Word := (c,other,p)::rest
      demand (source v == source w && Sync.payload v == Sync.payload w && Sync.roleTest.run v)
        "unexpected change beyond one locally allowed role"
      demand ((guard (w.length-1)).run v && !(guard w.length).run v &&
          !(guard (w.length+1)).run v) "wrong boundary behavior of finite test"
      changes := changes + 1
  demand ((guard 0).run []) "empty word"
  IO.println s!"Meet | {docs.size} official annotations, {changes} role corruptions at three cutoffs"

private def words : Nat → List Chars
  | 0 => [[]]
  | n+1 => (words n).flatMap fun x => ['a'::x,'b'::x]

private def checkLiteral (u : Chars) : IO Unit := do
  let xs := Binary.raw u
  let w := annotate xs
  let len := u.length
  demand (Binary.rawTest.run xs && Binary.format.run w && tags w == Binary.expected len &&
      w.flatMap Binary.inputBits == u && w.flatMap Binary.packetBits == u &&
      direct w == some (Binary.doc u)) "wrong fields on a binary literal"
  let sorted := u == List.replicate (u.count 'a') 'a' ++ List.replicate (u.count 'b') 'b'
  demand ((Binary.guard ['a','b']).run w == sorted && (Binary.guard ['a','a','b']).run w == sorted)
    "wrong run pattern or empty-run behavior"
  let c::cs := u.reverse | throw (IO.userError "empty test body")
  let swapped := ((if c == 'a' then 'b' else 'a') :: cs).reverse
  let v := align xs (Binary.doc swapped)
  demand (Binary.format.run v && v.flatMap Binary.inputBits == u &&
      v.flatMap Binary.packetBits == swapped && !(Choices.inspect v).ok)
    "changed last payload glyph was not isolated by the equalizer"

def run : IO Unit := do
  official
  let mut count := 0
  for n in [1:9] do
    for u in words n do
      checkLiteral u
      count := count + 1
  for n in [23,24,25,55,56,57,1024] do
    checkLiteral (List.replicate n 'a')
    checkLiteral (List.replicate n 'a' ++ ['b','a'])
    count := count + 2
  for xs in [[],['x'],['b','\n'],['a','~']] do
    demand (!Binary.rawTest.run (Binary.raw xs)) "malformed body"
  IO.println s!"Meet | {count} binary literals and same-length corruptions, 4 domain exclusions"

end CM.Meet.Test

def main : IO Unit := CM.Meet.Test.run
