import CM.Whole.Priority
import CM.Whole.Opening

/-! Test the control projections against the two real dispatchers.
We never enumerate profiles or construct the elimination grammar. -/
namespace ControlChecks
open CM CM.Whole

private def blockCases : List (String × List Opening.Kind) := [
  ("  \t", [.blank,.blank,.blank,.blank]),
  ("    x", [.indented,.indented,.text,.text]),
  ("> x", [.quote,.quote,.quote,.quote]),
  ("### hi", [.heading,.heading,.heading,.heading]),
  ("#######", [.text,.text,.text,.text]),
  ("~~~", [.fence,.fence,.fence,.fence]),
  ("```x`", [.text,.text,.text,.text]),
  ("<x>", [.html,.html,.text,.text]),
  ("<pre>", [.html,.html,.html,.html]),
  ("---", [.thematic,.thematic,.setext,.thematic]),
  ("- - -", [.thematic,.thematic,.thematic,.thematic]),
  ("===", [.text,.text,.setext,.text]),
  ("- ", [.item,.item,.setext,.item]),
  ("1. x", [.item,.item,.item,.item]),
  ("2. x", [.item,.item,.text,.item]),
  ("1234567890. x", [.text,.text,.text,.text])
]

private def blocks : IO Nat := do
  let mut good : List Opening.Token := []
  for (line,expected) in blockCases do
    let l : BlockGrammar.Line := ⟨line.toList,0⟩
    let facts := Opening.profile l
    -- Modes are ordered by interruption, then by missing container.
    let mut actual := #[]
    for i in [false,true] do
      for m in [false,true] do
        let v : BlockGrammar.View := ⟨l,if m then some .quote else none⟩
        let k := Opening.kind (BlockGrammar.opening v i)
        actual := actual.push k
        let t : Opening.Token := ⟨facts,i,m,k⟩
        unless Opening.correct t do
          throw (IO.userError s!"profile disagrees on {repr line}, interrupt={i}, missing={m}")
        let bad := { t with choice := if k == .text then .blank else .text }
        if Opening.machine.run (t :: bad :: good) then
          throw (IO.userError s!"bad decision passed on {repr line}")
        good := t :: good
    unless actual.toList == expected do
      throw (IO.userError s!"wrong block modes on {repr line}: {repr actual}")
  unless Opening.machine.run good do throw (IO.userError "valid block transcript rejected")
  return good.length

private def spans : List (String × Priority.Actions) := [
  ("", []),
  ("]", [(.text,1)]),
  ("[x]", [(.link,1),(.text,1),(.close,1)]),
  ("[x](u)", [(.link,1),(.text,1),(.close,4)]),
  ("![a][x]", [(.image,2),(.text,1),(.close,4)]),
  ("[[x]]]", [(.link,1),(.link,1),(.text,1),(.close,1),(.close,1),(.text,1)]),
  ("\\*", [(.escape,2)]),
  ("&amp;", [(.entity,5)]),
  ("&bogus;", [(.text,7)]),
  ("``a`b``", [(.code,7)]),
  ("``", [(.code,2)]),
  ("<a@b.c>", [(.auto,7)]),
  ("<a>", [(.html,3)]),
  ("**", [(.delim,2)]),
  ("  \n \t", [(.br,5)])
]

private def inlines : IO Nat := do
  let refs : Refs := ({} : Refs).insert "x" ⟨"/url",""⟩
  let mut count := 0
  for (src,expected) in spans do
    let some cert := SpanIG.certificate refs src | throw (IO.userError "no certificate")
    let actions := SpanIG.actions cert
    unless actions == expected do
      throw (IO.userError s!"unexpected actions on {repr src}: {repr actions}")
    unless (SpanIG.execute refs src cert).isSome do
      throw (IO.userError s!"canonical certificate rejected on {repr src}")
    let mut s : InlineGrammar.State := {refs,rest := src.toList}
    let mut stack := [false]
    for (k,n) in actions do
      let v := Priority.trials s.rest
      let b := stack.headD false
      unless Priority.winner v b == some k do throw (IO.userError "wrong priority")
      for j in SpanIG.priority do
        unless Priority.enabled v b j == (SpanIG.perform j s).isSome do
          throw (IO.userError s!"wrong eligibility for {repr j} on {repr src}")
        unless (SpanIG.fireSelected s j SpanIG.priority).isSome == (j == k) do
          throw (IO.userError "non-unique firing")
      let some t := SpanIG.perform k s | throw (IO.userError "chosen rule failed")
      unless s.rest.length == n + t.rest.length do throw (IO.userError "bad width")
      stack := Priority.update k b ++ stack.tail
      unless stack == Priority.stack t do throw (IO.userError "bracket stack diverged")
      s := t
      count := count + 1
    unless s.rest.isEmpty do throw (IO.userError "unread suffix")
  -- Each alternative works as an isolated text step, consumes the same
  -- number of characters and loses solely on the ordered test.
  for (src,n) in [("&amp;",5),("<a>",3),("<a@b.c>",7),("`",1)] do
    let s : InlineGrammar.State := {refs,rest := src.toList}
    let some t := SpanIG.perform .text s | throw (IO.userError "text trial failed")
    unless t.rest.isEmpty && (SpanIG.replay [(.text,n)] s).isNone do
      throw (IO.userError s!"text priority check on {repr src}")
  let s : InlineGrammar.State := {refs,rest := "[x](u)".toList}
  if (SpanIG.replay [(.link,1),(.text,1),(.close,1)] s).isSome then
    throw (IO.userError "wrong width passed ordered replay")
  return count

def run : IO Unit := do
  let b ← blocks
  let n ← inlines
  IO.println s!"Control | {b} block modes and corruptions, {n} inline steps, 5 replay rejections passed"

end ControlChecks

def main : IO Unit := ControlChecks.run
