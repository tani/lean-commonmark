import CM.Sync
import Lean.Data.Json

namespace CM.Sync.Checks

private def checkOne (n : Nat) (s html : String) : IO Unit := do
  let d := Surface.parse s
  let xs := s.toList
  let w := annotate xs
  let v := w.map project
  unless source w == xs && w.length == xs.length && tags w == roles s d do
    throw (IO.userError s!"unaligned cells {n}")
  unless direct w == some d && readTree w == some d && check w == some d do
    throw (IO.userError s!"unresolved syntax mismatch or replay {n}")
  unless (reconstruct w) == some (CM.parse s) &&
      (reconstruct w).map Html.render == some html do
    throw (IO.userError s!"tree or HTML mismatch {n}")
  unless Skeleton.read v == some (Skeleton.forest d.trees) &&
      v.flatMap edges == Surface.outline d.trees &&
      observe v == Stage.mark xs do
    throw (IO.userError s!"structural projection mismatch {n}")
  unless roleTest.run w && Layout.probe.run w && (Outline.probe Grammar.events).run w do
    throw (IO.userError s!"regular constraint failed {n}")
  if let (c,r,p)::rest := w then
    let alter : Role := if r == .text then .plain else .text
    let wrong := (c,alter,p)::rest
    let fake := (c,r,true,p.2)::rest
    unless (check wrong).isNone && (check fake).isNone && (direct fake).isNone do
      throw (IO.userError s!"accepted malformed word {n}")

private def capacity : IO Unit := do
  for n in [0,1,31,32,33,64,65,96,97] do
    let stream := List.replicate n (TreeCodec.Symbol.glyph '語')
    let ps := (Pack.split 32 3 stream).map (false,·)
    unless Layout.packetProbe.run ps && Layout.stream ps == stream.take 96 do
      throw (IO.userError s!"capacity boundary {n}")
  let d := Surface.parse (String.mk (List.replicate 100 'a'))
  let ps := packets 1 d
  unless ps == [(true,default)] && (decodePackets ps).isNone do
    throw (IO.userError "synthetic overflow lost its marker")
  let hole : List Packet := [(false,default),(false,⟨[.glyph 'a'],by decide⟩)]
  if Layout.packetProbe.run hole || Layout.packetProbe.run (ps ++ [(false,default)]) then
    throw (IO.userError "noncanonical packing accepted")
  unless (check Grammar.counterexample).isNone && reconstruct Grammar.counterexample == some [] do
    throw (IO.userError "grammar counterexample")

def run : IO Unit := do
  let js ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile "test/spec.json")).bind Lean.Json.getArr?)
  unless js.size == 652 do throw (IO.userError "wrong example count")
  for i in [:js.size] do
    let j := js[i]!
    checkOne (i+1) (← IO.ofExcept (j.getObjValAs? String "markdown"))
      (← IO.ofExcept (j.getObjValAs? String "html"))
  let extra := ["","あ\x00😃\r\n*い*","[x]: a\n[x]: b\n\n[x] ![x][]","> - foo\n>   - bar",
    String.mk (List.replicate 64 '>') ++ " z", "&#0; &amp; &#x1f600; \r# *x*"]
  for s in extra do checkOne 0 s (CM.toHtml s)
  capacity
  IO.println s!"Sync | {js.size} exact direct trees, skeletons, stages and HTML, {extra.length} extras"
  IO.println "Sync | role and marker mutations rejected, packet boundaries and synthetic overflow OK"

end CM.Sync.Checks

def main : IO Unit := CM.Sync.Checks.run
