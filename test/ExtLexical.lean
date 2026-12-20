import CM.Ext.CommonMark

/-! Runtime tests for the proof-erased observers. No state enumeration. -/
open CM CM.IG

private def words : Nat → List Chars
  | 0 => [[]]
  | n+1 => [] :: ['a','b','λ'].flatMap fun c => (words n).map (c :: ·)

private def expressions : List PEG :=
  let a := PEG.ch 'a'
  let b := PEG.ch 'b'
  let ab := a.seq b
  [.eps, .eof, .neg ab, .alt a ab, .alt ab a, .star (.alt .eps a),
   .star (.opt ab), .seq (.alt a ab) .eof, .seq (.star a) a,
   .star (.seq (.neg ab) .any), .seq (.star (.star a)) b,
   .seq (.star (.except (.ch 'λ'))) (.ch 'λ')]

private def cuts : IO Nat := do
  let mut n := 0
  for p in expressions do
    let test := PEG.Boundary.probe p
    let eof := Probe.after p (Probe.peg .eof)
    for xs in words 4 do
      let result := p.run xs
      unless eof.run xs == result.map (fun r => r.2.isEmpty) do
        throw (IO.userError "incorrect observation at PEG endpoint")
      unless (Probe.peg p).run xs == result.isSome do
        throw (IO.userError "incorrect PEG success test")
      n := n+2
      for i in [:xs.length+1] do
        let w := PEG.Boundary.mark (xs.take i) (xs.drop i)
        unless test.run w == (result == some (i,xs.drop i)) do
          throw (IO.userError s!"PEG cut on {String.mk xs} at {i}")
        n := n+1
      if test.run (xs.map some) || test.run (none :: none :: xs.map some) then
        throw (IO.userError "bad marker count accepted")
      n := n+2
  return n

private def html : IO Nat := do
  let cases := [("<a href='x'>","OpenTag"),("</a>","ClosingTag"),
    ("<!-- x -->","HTMLComment"),("<?x?>","ProcessingInstruction"),
    ("<!DOCTYPE html>","Declaration"),("<![CDATA[abc]]>","CDATA")]
  for (u,k) in cases do
    let xs := (u ++ "λ").toList
    unless Lex.htmlWinner.run xs == some k &&
        rawHtml xs == some (u,['λ']) &&
        (PEG.Boundary.probe Lex.htmlExpr).run (PEG.Boundary.mark u.toList ['λ']) do
      throw (IO.userError s!"lexical family {k}")
  unless Lex.htmlWinner.run "<a".toList == none && completeTag "<a>" && !completeTag "<a>λ" do
    throw (IO.userError "incomplete or trailing tag content")
  return cases.length + 1

private def labels : IO Nat := do
  let labelCases := [(List.replicate 999 'x',true),(List.replicate 1000 'x',false),
    ("x\\]y".toList,true),(" \t".toList,false),("x[y".toList,false)]
  for (body,ok) in labelCases do
    let xs := '[' :: body ++ [']','!']
    unless (ExtRefs.Labels.probe.run xs).isSome == ok &&
        (ExtRefs.Labels.afterGap.run (' ' :: xs)).join.isSome == ok do
      throw (IO.userError s!"label width {body.length}")
  let refs : Refs := ({} : Refs).insert "x" ⟨"/url",""⟩
  let hit := ExtRefs.Marked.probe (ExtRefs.project (fun _ => ()) refs) Option.isSome
  let refCases := [("[x]","",true),("[X]","[]",true),("[name]","[x]",true),
    ("[x]","[unknown]",false),("[x]","[",true),("[z]","[]",false)]
  for (part,z,ok) in refCases do
    unless hit.run (ExtRefs.Marked.mark part.toList z.toList) == ok do
      throw (IO.userError s!"reference at {part} | {z}")
  if hit.run [none,none] || hit.run ("[x]".toList.map some) then
    throw (IO.userError "malformed marked reference")
  return labelCases.length + refCases.length + 2

def main : IO Unit := do
  let n ← cuts
  let k ← html
  let l ← labels
  IO.println s!"Observers | {n} PEG checks, {k} HTML cases, {l} label/reference checks passed"
