import CM.Surface.Kind
import CM.Whole.References

/-!
# Physical source ranges for the block grammar

The block dispatcher decides which lines are consumed and which children
are entered. Ranges are half-open Unicode scalar offsets in the original
input. Blocks and definitions include the terminator of their last consumed
line, if present. Inline positions are projected back from the logical
text seen by the inline grammar.
-/

namespace CM.Surface
namespace Physical
open BlockGrammar
open Whole.References (Progress)

private structure File where
  lines : Source
  bounds : Array Nat

/-- One entry per physical line and a sentinel for the end of the file.
Normalization preserves scalar counts except for CRLF. -/
private def index (s : String) : File := Id.run do
  let lines := splitSource (normalize s)
  let mut bounds := #[0]
  let mut pos := 0
  let mut cr := false
  for c in s.toList do
    pos := pos + 1
    if c == '\n' && cr then bounds := bounds.pop
    if c == '\n' || c == '\r' then bounds := bounds.push pos
    cr := c == '\r'
  if bounds.size == lines.size then bounds := bounds.push pos
  return ⟨lines,bounds⟩

private def File.endOfLine (src : File) (i : Nat) : Nat :=
  src.bounds[i]! + src.lines[i]!.length

/-- Container prefixes may consume only part of a tab. In this case the
remaining indentation begins at the original tab. -/
private def File.offset (src : File) (i col : Nat) : Nat := Id.run do
  let mut pos := src.bounds[i]!
  let mut x := 0
  for c in src.lines[i]! do
    x := x + widthAt x c
    if x > col then break
    pos := pos + 1
  return pos

private structure Output where
  defs : Array Span := #[]
  nodes : Array Span := #[]

private def Output.emit (out : Output) (k : Kind) (a b : Nat) : Output :=
  { out with nodes := out.nodes.push ⟨k,a,b⟩ }

private def Output.close (out : Output) (i b : Nat) : Output :=
  { out with nodes := out.nodes.modify i (fun s => { s with stop := b }) }

private structure Piece where
  text : String
  start : Nat
  afterLine : Nat
  deriving Inhabited

/-- After trimLeft the logical line is a suffix of its physical line,
even if container indentation has split a tab. -/
private def piece (src : File) (i : Nat) (l : Line) : Piece :=
  let s := (String.mk l.chars).trimLeft
  ⟨s,src.endOfLine i - s.length,src.bounds[i+1]!⟩

/-- For each logical character store both physical boundaries. In particular
the end of a break can differ from the start of the next character when
the next line has a quote marker or indentation. -/
private def origins (pieces : Array Piece) : Array (Nat × Nat) := Id.run do
  let mut points := #[]
  for p in pieces do
    let e := p.start + p.text.length
    for j in [p.start:e] do
      points := points.push (j,j+1)
    points := points.push (e,p.afterLine)
  return points.pop

/-- A run of one-line definitions ordinarily shares the tail following
each newline. Check that candidate before traversing a long suffix. The
fallback also covers definitions with multiline labels and titles. -/
private def afterDefinition (total used : Nat) (before after : Chars) : Nat :=
  let width := (before.takeWhile (· != '\n')).length + 1
  let rest := before.drop width
  if withPtrEq rest after (fun _ => rest.length == after.length)
      (fun h => by simp [h]) then min total (used + width)
  else total - after.length

private def gather (inlineSpans : String → List Span) (pieces : Array Piece)
    (kind : Kind) (stop : Nat) (out : Output) : Output × Bool := Id.run do
  let points := origins pieces
  let mut tail := (String.intercalate "\n" (pieces.toList.map Piece.text)).toList
  let mut out := out
  let mut used := 0
  -- Every successful definition consumes at least one whole line.
  for _ in [:pieces.size] do
    let some (_,_,rest) := refDef tail | break
    let next := afterDefinition points.size used tail rest
    let b := if rest.isEmpty then pieces.back!.afterLine else points[next-1]!.2
    out := { out with defs := out.defs.push ⟨.definition,points[used]!.1,b⟩ }
    tail := rest
    used := next
  let raw := String.mk tail
  let text := raw.trim
  if text.isEmpty then return (out,false)
  let base := used + (raw.length - raw.trimLeft.length)
  out := out.emit kind points[base]!.1 stop
  let endText := points[base + text.length - 1]!.2
  for span in inlineSpans text do
    let a := ((points[base + span.start]?).map Prod.fst).getD endText
    let b := if span.stop ≤ span.start then a
             else ((points[base + span.stop - 1]?).map Prod.snd).getD endText
    out := out.emit span.kind a b
  return (out,true)

/-- Replay just the lines assigned by the dispatcher. A setext underline
following definitions alone starts a new logical text segment (§4.7). -/
private def paragraphSpans (src : File) (inlineSpans : String → List Span)
    (path : Path) (i next : Nat) (first : Line) (out : Output) : Output := Id.run do
  let mut pieces := #[piece src i first]
  let mut out := out
  for j in [i+1:next] do
    let v := view path src.lines[j]!
    if let .setext _ := opening v true then
      let (more, heading) := gather inlineSpans pieces .heading src.bounds[j+1]! out
      if heading then return more
      out := more
      pieces := #[]
    pieces := pieces.push (piece src j v.line)
  return (gather inlineSpans pieces .para src.bounds[next]! out).1

private def leaf (src : File) (inlineSpans : String → List Span)
    (path : Path) (i next : Nat) (l : Line) (op : Opening) (out : Output) : Output := Id.run do
  let start := src.offset i l.col
  let stop := src.bounds[next]!
  match op with
  | .indented | .fence _ => return out.emit .codeBlock start stop
  | .html _ => return out.emit .htmlBlock start stop
  | .thematic => return out.emit .thematic start stop
  | .heading level text =>
    let body := (String.mk ((l.strip 4).chars.drop level)).trimLeft
    let base := src.endOfLine i - body.length
    let mut out := out.emit .heading start stop
    for span in inlineSpans text do
      out := out.emit span.kind (base + span.start) (base + span.stop)
    return out
  | .text | .setext _ => return paragraphSpans src inlineSpans path i next l out
  | _ => return out

/-- Reserve container entries before descending. The sequence's pending batch
decides if a sibling item extends the existing list instead of opening one.
The definition tape need not be carried here. The block dispatcher never
reads it, and `gather` records every binding separately. -/
private def walk (src : File) (inlineSpans : String → List Span) :
    Nat → Input → Output → Progress × Output
  | 0, input, out => (⟨{},input.idx,[]⟩,out)
  | depth+1, input, out => Id.run do
    let mut c : Progress := ⟨{},input.idx,[]⟩
    let mut out := out
    let mut listIndex := 0
    for _ in [input.idx:src.lines.size] do
      match Whole.References.dispatch src.lines input c with
      | .stop => break
      | .advance next =>
        let v := input.current src.lines c.pos
        out := leaf src inlineSpans input.path c.pos next.pos v.line (opening v false) out
        c := { next with events := [] }
      | .enter child merge =>
        let v := input.current src.lines c.pos
        let start := src.offset c.pos v.line.col
        let op := opening v false
        if let .item m := op then
          if c.seq.pending.map Batch.delim != some m.delim then
            listIndex := out.nodes.size
            out := out.emit (if m.start.isSome then .orderedList else .bulletList) start start
        let nodeIndex := out.nodes.size
        let container := match op with | .item _ => Kind.item | _ => Kind.quote
        let (body,more) := walk src inlineSpans depth child (out.emit container start start)
        let stop := src.bounds[body.pos]!
        out := more.close nodeIndex stop
        if container == .item then out := out.close listIndex stop
        c := ⟨merge body.seq,body.pos,[]⟩
    return (c,out)

end Physical

/-- Physical ranges of definitions in encounter order (including duplicates)
and of the block and inline trees in preorder. The callback consumes exactly
the text of each paragraph or heading seen by the inline grammar. -/
def blockSpans (inlineSpans : String → List Span) (src : String) : List Span × List Span :=
  let file := Physical.index src
  let (_,out) := Physical.walk file inlineSpans (src.length + 1) ⟨#[],0,none⟩ {}
  (out.defs.toList,out.nodes.toList)

end CM.Surface
