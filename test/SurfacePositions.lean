import CM.Surface.Annotation
import Lean.Data.Json

/-!
Run with `lake env lean --run test/SurfacePositions.lean` after building
`CM.Surface.Annotation`. The projection theorems hold for arbitrary
positions. Here we check the physical offsets supplied by the grammar.
-/
namespace SurfacePositions
open CM.Surface

/-- Offsets count Unicode scalars in the original spelling. Adjacent links
have identical targets but only the first one consults the definition. -/
private def examples : List (String × Positions) := [
  ("[x]: p\r\n[x][x][x](p)\r\n",
    [⟨.definition,0,8⟩],
    [⟨.para,8,22⟩,⟨.reference,8,14⟩,⟨.text,9,10⟩,⟨.link,14,20⟩,⟨.text,15,16⟩]),
  ("> **あ\r\n> 😀**\r\n", [],
    [⟨.quote,0,14⟩,⟨.para,2,14⟩,⟨.strong,2,12⟩,⟨.text,4,5⟩,⟨.softBreak,5,7⟩,⟨.text,9,10⟩]),
  ("1.   ### A😀\n2.   *é*\n", [],
    [⟨.orderedList,0,21⟩,⟨.item,0,12⟩,⟨.heading,5,12⟩,⟨.text,9,11⟩,⟨.item,12,21⟩,
     ⟨.para,17,21⟩,⟨.emph,17,20⟩,⟨.text,18,19⟩]),
  ("> - [abc]: /one\r\n>   [abc]: /two\r\n>   [abc]あ\r\n>   β\r\n",
    [⟨.definition,4,17⟩,⟨.definition,21,34⟩],
    [⟨.quote,0,53⟩,⟨.bulletList,2,53⟩,⟨.item,2,53⟩,⟨.para,38,53⟩,⟨.reference,38,43⟩,
     ⟨.text,39,42⟩,⟨.text,43,44⟩,⟨.softBreak,44,46⟩,⟨.text,50,51⟩]),
  ("[x]:\r\n /u\r\n \"A\"\r\n[x]\r\n", [⟨.definition,0,17⟩],
    [⟨.para,17,22⟩,⟨.reference,17,20⟩,⟨.text,18,19⟩]),
  ("> [d]: /u\n> ---\n> ===\n", [⟨.definition,2,10⟩],
    [⟨.quote,0,22⟩,⟨.heading,12,22⟩,⟨.text,12,15⟩]),
  ("> \t α\r\n>   β\r\n", [],
    [⟨.quote,0,14⟩,⟨.para,4,14⟩,⟨.text,4,5⟩,⟨.softBreak,5,7⟩,⟨.text,11,12⟩]),
  ("~~~\n~~\nx\n", [], [⟨.codeBlock,0,9⟩])
]

/-- The two tracks share one stack so definition tags must nest correctly
with list items and quotes. The schedule must be monotone before serialization
or the encoder would silently clamp a backwards step to the cursor. -/
private def placed (s : String) (d : Document) (p : Positions) : Bool := Id.run do
  if d.definitions.length != p.1.length then return false
  let mut defs := p.1
  let mut nodes := p.2
  let mut stack : List Span := []
  let mut cursor := 0
  let mut lastDef := 0
  for (i,tag) in schedule d p do
    if i < cursor || i > s.length then return false
    cursor := i
    let (enter,k) := match tag with | .inl b => (b,Kind.definition) | .inr e => e
    if enter then
      let ranges := if k == .definition then defs else nodes
      let a :: rest := ranges | return false
      if a.kind != k || a.start != i || a.stop ≤ i then return false
      if k == .definition then
        if i < lastDef then return false
        lastDef := a.stop
        defs := rest
      else nodes := rest
      stack := a :: stack
    else
      let a :: rest := stack | return false
      if a.kind != k || a.stop != i then return false
      stack := rest
  return defs.isEmpty && nodes.isEmpty && stack.isEmpty

/-- Recover the physical event offsets from an actual serialized word. -/
private def recover (w : Word) : List Placed := Id.run do
  let mut i := 0
  let mut out := []
  for letter in w do
    match letter with
    | .inl _ => i := i + 1
    | .inr tag => out := (i,tag) :: out
  return out.reverse

private def verify (s : String) (expected : Option Positions := none) : IO Unit := do
  let d := parse s
  let p := positions s d
  if let some want := expected then
    unless p == want do
      throw (IO.userError s!"offset mismatch for {repr s}\nexpected {repr want}\nactual {repr p}")
    let w := annotate s.toList
    unless source w == s.toList && recover w == schedule d want do
      throw (IO.userError s!"wrong serialized offsets for {repr s}")
  unless placed s d p do
    throw (IO.userError s!"misplaced structural events for {repr s}\nranges {repr p}")

private def quoteLines (s : String) : String :=
  let lines := s.splitOn "\n"
  let lines := if s.endsWith "\n" then lines.dropLast else lines
  String.intercalate "\n" (lines.map ("> " ++ ·))

private def prefixes := #["","  ","> ","> > ","- ","- \t ","1. ","  2. ",">\t","- > "," -\t> "]
private def bodies := #[
  "😀","Ａ"," ","\t","# 本","[x]: /y","[x]: /z","[x]","[x]:\r\n    /a\n \"title\"",
  "---","===","~~~","\x00","*A*","```","","α ","***b**a*","a\\","* * *","> * ","#\t ##","x  ","\t# a"]
private def endings := #["\r","\n","\r\n"]

/-- Reproducible mixtures of the same tokens with independent prefixes and
line endings, including partial tabs, missing quote markers and NUL. -/
private def sample (g : StdGen) : String × StdGen := Id.run do
  let (n,init) := randNat g 1 7
  let mut gen := init
  let mut s := ""
  for _ in [:n] do
    for choices in [prefixes,bodies,endings] do
      let (i,next) := randNat gen 0 (choices.size-1)
      s := s ++ choices[i]!
      gen := next
  return (s,gen)

def run : IO Unit := do
  for (s,p) in examples do verify s (some p)
  let raw ← IO.FS.readFile "test/spec.json"
  let docs ← IO.ofExcept (Lean.Json.parse raw >>= Lean.Json.getArr?)
  unless docs.size == 652 do throw (IO.userError "Expected 652 CommonMark examples")
  for doc in docs do
    let s ← IO.ofExcept (doc.getObjValAs? String "markdown")
    for t in [s,s.replace "\n" "\r\n",s.replace "\n" "\r",quoteLines s] do verify t
  let count := 4000
  let mut g := mkStdGen 42
  for _ in [:count] do
    let (s,next) := sample g
    verify s
    g := next
  IO.println s!"Positions | {examples.length} exact, {docs.size} spec, {3*docs.size} variants, {count} generated passed"

end SurfacePositions

def main : IO Unit := SurfacePositions.run
