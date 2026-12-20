import CM.Sync.Choices.Check
import CM.Sync.Choices.Exact
import CM.Sync.Choices.Keys
import CM.IGSearch
import Lean.Data.Json

/-! Bounded certificate search complements the unbounded proof in
`CM.Sync.Choices.Exact`. The other tests exercise the independent scans of
a synchronized word, including deliberately inconsistent annotations. -/
namespace CM.Sync.ChoicesTest
open Choices

private def input (n m : Nat) := ticks n ++ ['\n'] ++ ticks m

private def search (start : Compare.Name) (xs : Chars) (expected : Bool) : IO Unit := do
  let g := Compare.grammar start
  let cert := g.search (xs.length + 2) xs
  unless cert.isSome == expected do
    throw (IO.userError s!"unexpected {repr start} search result on {repr xs}")
  if let some proof := cert then
    unless g.check proof xs do
      throw (IO.userError s!"invalid {repr start} certificate on {repr xs}")

private def fence (n m : Nat) : IO Unit := do
  let xs := input n m
  let w := annotate xs
  unless (Choices.inspect w).ok do throw (IO.userError s!"validator mismatch on {n},{m}")
  let close := decide (n ≤ m)
  let last : Role := if close then .fenceClose else .codeBlock
  let rs := List.replicate n Role.fenceOpen ++ [.codeBlock] ++ List.replicate m last
  let d : Surface.Document := if close then ⟨[],[.code "" ""]⟩ else body m
  unless pairTest.run xs && source w == xs && tags w == rs &&
      (Choices.roleTest .fenceClose).run w == close && (Choices.roleTest .codeBlock).run w == !close do
    throw (IO.userError s!"role mismatch on widths {n}, {m}")
  unless Layout.probe.run w && direct w == some d && emptyTest.run w == close &&
      bodyTest.run w == !close && (w.map glyphs).sum == (if close then 0 else m) do
    throw (IO.userError s!"field mismatch on widths {n}, {m}")
  if !close && m ≥ 96 then
    unless (w.filter (fun a => glyphs a > 0)).length ≥ 4 do
      throw (IO.userError "expected tilde glyphs in at least four cells")

/-- Keep the original source when replacing its tree track. -/
private def replacePackets (w : Word) (ps : List Packet) : Word :=
  w.zipWith (fun a p => (a.1,a.2.1,p)) ps

private def corrupt : IO Unit := do
  let w := annotate (input 9 4)
  let (c,_,p)::rest := w | throw (IO.userError "missing fence")
  let wrongRole : Word := (c,.plain,p)::rest
  unless !(Choices.roleTest .codeBlock).run wrongRole && bodyTest.run wrongRole &&
      Layout.probe.run wrongRole && (wrongRole.map glyphs).sum == 4 do
    throw (IO.userError "wrong opening role")
  -- A valid shorter field still passes the format check.
  let short := replacePackets w (packets w.length (body 3))
  unless (Choices.roleTest .codeBlock).run short && bodyTest.run short && Layout.probe.run short &&
      (short.map glyphs).sum == 3 && direct short == some (body 3) do
    throw (IO.userError "wrong glyph count")
  -- Alter only the body's final LF while preserving its tilde count.
  let bad := replacePackets w (packets w.length ⟨[],[.code "" "~~~~x"]⟩)
  unless (Choices.roleTest .codeBlock).run bad && !bodyTest.run bad && !emptyTest.run bad &&
      Layout.probe.run bad && (bad.map glyphs).sum == 4 do
    throw (IO.userError "wrong field terminator")
  let empty := replacePackets w (packets w.length ⟨[],[.code "" ""]⟩)
  unless (Choices.roleTest .codeBlock).run empty && !bodyTest.run empty && emptyTest.run empty &&
      Layout.probe.run empty do
    throw (IO.userError "empty field on a shorter second line")
  -- Move the whole short packet one cell to the right.
  let shifted := replacePackets w (default :: (payload w).dropLast)
  unless (Choices.roleTest .codeBlock).run shifted && bodyTest.run shifted &&
      (shifted.map glyphs).sum == 4 && !Layout.probe.run shifted do
    throw (IO.userError "misaligned packets")
  let replay := replacePackets w ((true,p.2) :: payload rest)
  unless (Choices.roleTest .codeBlock).run replay && !bodyTest.run replay && !Layout.probe.run replay do
    throw (IO.userError "spurious replay marker")
  let broken := [wrongRole,short,bad,empty,shifted,replay]
  let reports : List Report := [
    ⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,false⟩,⟨true,true,false⟩,
    ⟨false,true,true⟩,⟨false,true,false⟩]
  unless broken.map Choices.inspect == reports do
    throw (IO.userError s!"wrong choice diagnoses {repr (broken.map Choices.inspect)}")
  for v in broken do
    unless source v == source w && (Sync.check v).isNone do
      throw (IO.userError "corrupted annotation passed the canonical checker or lost source")

private def missing : ExtRefs.Key :=
  ⟨normalizeLabel "missing-label", "missing-label".toList, by decide, rfl⟩

/-- Cross-query all encountered keys on every document, exercising both
presence and absence. The added example has two spellings of one key. -/
private def references : IO Unit := do
  let file ← IO.FS.readFile "test/spec.json"
  let docs ← IO.ofExcept (Lean.Json.parse file >>= Lean.Json.getArr?)
  unless docs.size == 652 do throw (IO.userError "expected 652 examples")
  let duplicate := "[Straße]: /first\n[STRASSE]: /second\n\n[straße]\n"
  let mut inputs := #[duplicate]
  for doc in docs do
    inputs := inputs.push (← IO.ofExcept (doc.getObjValAs? String "markdown"))
  let mut queries := [missing]
  let mut cases := #[]
  for s in inputs do
    let w := annotate s.toList
    let d := Surface.parse s
    unless direct w == some d do throw (IO.userError s!"direct decoding on {repr s}")
    unless (Choices.inspect w).ok && (generalReport w s.toList).ok do
      throw (IO.userError s!"choice checker failed on {repr s}")
    let found := table.run w
    if s == duplicate then
      let [(k,_),(j,_)] := d.definitions | throw (IO.userError "lost duplicate definitions")
      unless k == j && (found k).isSome && (found missing).isNone do
        throw (IO.userError "wrong presence for duplicate label")
      -- A misplaced binding in the tree must be forgotten at the document boundary.
      let malformed : Word :=
        [('x',.plain,false,⟨[.binding k,.tag .doc,.binding missing],by simp⟩)]
      let beforeDoc := table.run malformed
      unless (beforeDoc k).isSome && (beforeDoc missing).isNone do
        throw (IO.userError "binding outside the definition tape")
    queries := d.definitions.map Prod.fst ++ queries
    cases := cases.push (found, Surface.presence d.definitions)
  let keys := queries.eraseDups
  for (found,expected) in cases do
    for k in keys do
      unless found k == expected k do
        throw (IO.userError s!"presence mismatch on key {repr k.val}")
  IO.println s!"Choice table | {docs.size} spec, 1 duplicate, {keys.length} keys per input"

def run : IO Unit := do
  for n in [0:16] do
    for m in [0:16] do
      let xs := input n m
      let ok := decide (3 ≤ n ∧ 0 < m)
      unless pairTest.run xs == ok do throw (IO.userError s!"pair shape on {n}, {m}")
      search .close xs (ok && n ≤ m)
      search .short xs (ok && m < n)
      if ok then fence n m
  -- One full cell, a split field, a long body, equality and a longer closer.
  for (n,m) in [(25,24),(26,25),(130,119),(130,130),(130,131)] do fence n m
  corrupt
  IO.println "Choices | 256 width pairs, two grammar starts, 5 larger pairs, 6 corruptions"
  references

end CM.Sync.ChoicesTest

def main : IO Unit := CM.Sync.ChoicesTest.run
