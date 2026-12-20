import CM.LexProof

/-!
CommonMark §§2.2, 4–5. The inherited attributes of a block sequence are the
open containers (outermost first) and the position in the original line array.
A child consumes a *prefix* of the remaining lines. It synthesizes blocks, the
extended reference environment, and blank-line information for its parent.
Only a paragraph may consume a line with an incomplete container prefix.
-/
namespace CM.BlockGrammar

def space (c : Char) : Bool := c == ' ' || c == '\t'

/-- A cursor retains the absolute tab stop even inside nested containers. -/
structure Line where
  chars : Chars
  col : Nat := 0
  deriving Inhabited, Repr

def Line.blank (l : Line) := l.chars.all space

def Line.skip (l : Line) (n : Nat) : Line :=
  ⟨l.chars.drop n, l.col + n⟩

def widthAt (col : Nat) (c : Char) : Nat :=
  if c == '\t' then 4 - col % 4 else 1

def stripColumns (col n : Nat) : Chars → Line
  | [] => ⟨[], col⟩
  | c :: cs =>
    if !space c || n == 0 then ⟨c :: cs, col⟩
    else
      let w := widthAt col c
      if w > n then ⟨List.replicate (w - n) ' ' ++ cs, col + n⟩
      else stripColumns (col + w) (n - w) cs

/-- Strip at most `n` indentation columns. A partly consumed tab leaves
spaces. Tabs strictly inside literal code or HTML survive verbatim. -/
def Line.strip (l : Line) (n : Nat) : Line := stripColumns l.col n l.chars

/-- A block quote eats exactly one optional space after its marker. -/
def quoteMarker (l : Line) : Option Line := do
  let p := l.strip 3
  guard (p.chars.head? == some '>')
  return (p.skip 1).strip 1

inductive Frame where
  | quote
  | item (width : Nat)
  deriving Repr, Inhabited

abbrev Path := Array Frame
abbrev Source := Array Chars

structure View where
  line : Line
  missing : Option Frame := none
  deriving Repr, Inhabited

def containerRules : List (Rule (Frame × Line) Line) := [
  rule "BlockQuote → indent(0..3) '>' space?" fun
    | (.quote, l) => quoteMarker l
    | _ => none,
  rule "ListItem[w] → indent(w) | blank" fun
    | (.item w, l) =>
      let p := l.strip w
      if p.col == l.col + w || p.blank then some p else none
    | _ => none
]

def view (path : Path) (input : Chars) : View := Id.run do
  let mut l : Line := ⟨input, 0⟩
  for frame in path do
    let some p := derive containerRules (frame, l) | return ⟨l, some frame⟩
    l := p
  return ⟨l, none⟩

structure Marker where
  delim : Char
  start : Option Nat
  width : Nat
  body : Line
  deriving Inhabited, Repr

/-- Marker delimiter, ordered start (if any), and digit count. -/
def markerRules : List (Rule Chars (Char × Option Nat × Nat)) := [
  rule "Bullet → '-' | '+' | '*'" fun xs => do
    let c ← xs.head?
    guard ("-+*".contains c)
    return (c, none, 0),
  rule "Ordered → digit{1,9} ('.' | ')')" fun xs => do
    let ds := (xs.take 10).takeWhile Char.isDigit
    guard (ds.length ≤ 9)
    let n ← (String.mk ds).toNat?
    let c ← (xs.drop ds.length).head?
    guard (c == '.' || c == ')')
    return (c, some n, ds.length)
]

/-- Width includes indentation before the marker. A blank first line or
a gap exceeding four columns leaves a one-column separator (§5.2). -/
def marker (l : Line) : Option Marker := do
  let p := l.strip 3
  let (delim, start, n) ← derive markerRules p.chars
  let q := p.skip (n + 1)
  guard (q.chars.isEmpty || space (q.chars.headD 'x'))
  let r := q.strip 5
  let gap := if r.blank || r.col - q.col > 4 then 1 else r.col - q.col
  return ⟨delim, start, q.col - l.col + gap, q.strip gap⟩

inductive HtmlEnd where
  | verbatim
  | untilToken (s : String)
  | blank
  deriving Repr, Inhabited

def verbatimTags := ["pre", "script", "style", "textarea"]

def blockTags :=
  ("address article aside base basefont blockquote body caption center col colgroup " ++
   "dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset " ++
   "h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu menuitem nav " ++
   "noframes ol optgroup option p param search section summary table tbody td tfoot th " ++
   "thead title tr track ul").splitOn " "

structure TagLine where
  raw : String
  closing : Bool
  name : String
  rest : Chars
  interrupt : Bool

def tagLine (cs : Chars) (interrupt : Bool) : TagLine :=
  let closing := (cs.drop 1).head? == some '/'
  let body := cs.drop (if closing then 2 else 1)
  let name := body.takeWhile (fun c => c.isAlphanum || c == '-')
  ⟨String.mk cs, closing, (String.mk name).toLower, body.drop name.length, interrupt⟩

def tagBoundary (t : TagLine) : Bool :=
  t.rest.isEmpty || space (t.rest.headD 'x') || t.rest.head? == some '>'

def htmlRules : List (Rule TagLine HtmlEnd) := [
  rule "HTML₁ → '<' verbatim-name boundary" fun t => do
    guard (!t.closing && verbatimTags.contains t.name && tagBoundary t)
    return .verbatim,
  rule "HTML₂ → '<!--'" fun t => do
    guard (t.raw.startsWith "<!--")
    return .untilToken "-->",
  rule "HTML₃ → '<?'" fun t => do
    guard (t.raw.startsWith "<?")
    return .untilToken "?>",
  rule "HTML₄ → '<!' letter" fun t => do
    guard (t.raw.startsWith "<!" && ((t.raw.toList.drop 2).headD ' ').isAlpha)
    return .untilToken ">",
  rule "HTML₅ → '<![CDATA['" fun t => do
    guard (t.raw.startsWith "<![CDATA[")
    return .untilToken "]]>",
  rule "HTML₆ → '<' '/'? block-name boundary" fun t => do
    guard (blockTags.contains t.name && (tagBoundary t || ['/', '>'].isPrefixOf t.rest))
    return .blank,
  rule "HTML₇ → complete-tag space* EOL" fun t => do
    guard (!t.interrupt && (t.closing || !verbatimTags.contains t.name))
    guard (completeTag t.raw.trimRight)
    return .blank
]

def HtmlEnd.closes (e : HtmlEnd) (s : String) : Bool :=
  match e with
  | .blank => false
  | .untilToken token => (s.splitOn token).length > 1
  | .verbatim => verbatimTags.any fun name =>
      (s.toLower.splitOn ("</" ++ name ++ ">")).length > 1

structure Fence where
  tick : Char
  width : Nat
  indent : Nat
  info : String
  deriving Repr, Inhabited

def Fence.closes (f : Fence) (l : Line) : Bool :=
  let cs := (l.strip 3).chars
  let n := (cs.takeWhile (· == f.tick)).length
  n ≥ f.width && (cs.drop n).all space

inductive Opening where
  | blank
  | indented
  | quote (body : Line)
  | heading (level : Nat) (text : String)
  | fence (f : Fence)
  | html (e : HtmlEnd)
  | setext (level : Nat)
  | thematic
  | item (m : Marker)
  | text
  deriving Repr, Inhabited

/-- Inherited context for a line. The interrupt restrictions on list markers
apply only when the paragraph remains in its container. A missing
container prefix allows a fresh list at the enclosing level. -/
structure Context where
  input : View
  cs : Chars
  indent : Nat
  interrupt : Bool

def openingRules : List (Rule Context Opening) := [
  rule "Blank → space*" fun x => do
    guard (x.cs.all space)
    return .blank,
  rule "IndentedCode → indent(4) nonblank" fun x => do
    guard (x.indent ≥ 4)
    return if x.interrupt then .text else .indented,
  rule "BlockQuote → quote-marker Blocks" fun x => do
    return .quote (← quoteMarker x.input.line),
  rule "ATX → '#'{1,6} (space content)? EOL" fun x => do
    let n := (x.cs.takeWhile (· == '#')).length
    guard (1 ≤ n && n ≤ 6)
    let body := x.cs.drop n
    guard (body.isEmpty || space (body.headD 'x'))
    let text := (String.mk body).trimRight
    let cut := text.dropRightWhile (· == '#')
    let trim := if space (cut.toList.getLastD 'x') then cut else text
    return .heading n trim.trim,
  rule "FencedCode → fence-run info EOL" fun x => do
    let c ← x.cs.head?
    guard (c == '`' || c == '~')
    let n := (x.cs.takeWhile (· == c)).length
    guard (n ≥ 3)
    let info := String.mk (x.cs.drop n)
    guard (c != '`' || !info.contains '`')
    return .fence ⟨c, n, x.indent, unescape info.trim⟩,
  rule "HTMLBlock → HTML₁ | … | HTML₇" fun x => do
    guard (x.cs.head? == some '<')
    return .html (← derive htmlRules (tagLine x.cs x.interrupt)),
  rule "Setext → ('='+ | '-'+) space* EOL" fun x => do
    guard (x.interrupt && x.input.missing.isNone)
    let c ← x.cs.head?
    guard ((c == '=' || c == '-') && (x.cs.dropWhile (· == c)).all space)
    return .setext (if c == '=' then 1 else 2),
  rule "ThematicBreak → (same-marker space*){3,}" fun x => do
    let c ← x.cs.head?
    guard ("-_*".contains c && x.cs.all (fun d => d == c || space d))
    guard ((x.cs.filter (· == c)).length ≥ 3)
    return .thematic,
  rule "ListItem → list-marker padding Blocks" fun x => do
    let m ← marker x.input.line
    guard (!x.interrupt || x.input.missing.isSome || (m.start.getD 1 == 1 && !m.body.blank))
    return .item m,
  rule "Paragraph → nonblank" fun _ => some .text
]

def opening (v : View) (interrupt : Bool) : Opening :=
  let l := v.line.strip 4
  (derive openingRules ⟨v, l.chars, l.col - v.line.col, interrupt⟩).getD .text

/-- A literal leaf either consumes a line, consumes and closes, consumes
only its closing delimiter, or leaves the next line to its parent. -/
inductive Literal where
  | indented
  | fence (f : Fence)
  | html (e : HtmlEnd)
  deriving Repr, Inhabited

inductive Action where
  | keep (s : String)
  | last (s : String)
  | close
  | stop
  deriving Repr, Inhabited

def literalRules : List (Rule (Literal × Line) Action) := [
  rule "IndentedCode → indent(4) body | blank" fun
    | (.indented, l) =>
      let p := l.strip 4
      if p.col < l.col + 4 && !p.blank then some .stop else some (.keep (String.mk p.chars))
    | _ => none,
  rule "FencedCode[f] → end-fence(f) | dedent(f) body" fun
    | (.fence f, l) =>
      if f.closes l then some .close else some (.keep (String.mk (l.strip f.indent).chars))
    | _ => none,
  rule "HTMLBlock[6,7] → nonblank*" fun
    | (.html .blank, l) => if l.blank then some .stop else some (.keep (String.mk l.chars))
    | _ => none,
  rule "HTMLBlock[1..5] → body* terminating-line?" fun
    | (.html e, l) =>
      let s := String.mk l.chars
      if e.closes s then some (.last s) else some (.keep s)
    | _ => none
]

/-- Recurse on the number of available lines. `first` may have had
container markers removed by the parent. The cursor advances precisely on
keep, last and close. No newline is inserted for the closing fence. -/
def literalBody (kind : Literal) (src : Source) (path : Path) (atLine : Nat) (first : Line) :
    Nat → Nat → Array String → Array String × Nat
  | 0, pos, out => (out, pos)
  | n+1, pos, out =>
    let v := if pos == atLine then View.mk first none else view path src[pos]!
    if v.missing.isSome then (out, pos)
    else
      match (derive literalRules (kind, v.line)).getD .stop with
      | .stop => (out, pos)
      | .close => (out, pos+1)
      | .last s => (out.push (s ++ "\n"), pos+1)
      | .keep s => literalBody kind src path atLine first n (pos+1) (out.push (s ++ "\n"))

def literal (kind : Literal) (src : Source) (path : Path) (atLine : Nat) (first : Line) :
    Block × Nat := Id.run do
  let start := match kind with | .fence _ => atLine + 1 | _ => atLine
  let (lines, next) := literalBody kind src path atLine first (src.size - start) start #[]
  match kind with
  | .indented =>
    -- Trailing blank lines belong to the enclosing sequence (§4.4).
    let body := lines.popWhile fun s => s.toList.all fun c => c == '\n' || space c
    return (.code "" (String.join body.toList), max (atLine+1) (next - (lines.size - body.size)))
  | .fence f => return (.code f.info (String.join lines.toList), next)
  | .html _ => return (.raw (String.join lines.toList), next)

/-- Reference definitions form the longest initial sequence of definitions
within a paragraph. Insertion order gives the first definition priority. -/
def consumeDefs (env : Refs) (rest : Chars) : Refs × Chars :=
  match _h : refDef rest with
  | none => (env, rest)
  | some (key, target, tail) => consumeDefs (env.insertIfNew key target) tail
termination_by rest.length
decreasing_by exact (refDef_progress _h).2

def definitions (refs : Refs) (text : String) : Refs × String :=
  let (env, rest) := consumeDefs refs text.toList
  (env, (String.mk rest).trim)

/-- Setext lookahead precedes thematic-break recognition only for a nonempty
paragraph with *all* its container prefixes present. -/
def paragraph (src : Source) (path : Path) (atLine : Nat) (first : Line) (refs : Refs) :
    Option Block × Nat × Refs := Id.run do
  let mut lines := #[(String.mk first.chars).trimLeft]
  let mut next := atLine + 1
  let mut currentRefs := refs
  for i in [atLine + 1:src.size] do
    let v := view path src[i]!
    match opening v true with
    | .setext level =>
      let (env, text) := definitions currentRefs (String.intercalate "\n" lines.toList)
      if !text.isEmpty then return (some (.heading level text), i + 1, env)
      -- An underline following only definitions remains paragraph text (§4.7).
      currentRefs := env
      lines := #[(String.mk v.line.chars).trimLeft]
      next := i + 1
    | .text =>
      lines := lines.push (String.mk v.line.chars).trimLeft
      next := i + 1
    | _ => break
  let (env, text) := definitions currentRefs (String.intercalate "\n" lines.toList)
  return (if text.isEmpty then none else some (.para text), next, env)

/-- Adjacent items of the same marker kind synthesize one list node. -/
structure Batch where
  delim : Char
  start : Option Nat
  tight : Bool
  items : List (List Block)
  deriving Repr, Inhabited

structure Sequence where
  done : List Block := []
  pending : Option Batch := none
  seen : Bool := false
  separated : Bool := false
  gap : Bool := false
  deriving Repr, Inhabited

def Sequence.finish (s : Sequence) : List Block :=
  match s.pending with
  | none => s.done
  | some b => .list b.start b.tight b.items.reverse :: s.done

def Sequence.add (s : Sequence) (node : Option Block) : Sequence :=
  let done := match node with | none => s.finish | some b => b :: s.finish
  { done, seen := true, separated := s.separated || (s.seen && s.gap) }

def Sequence.item (s : Sequence) (m : Marker) (body : Sequence) : Sequence :=
  let blocks := body.finish.reverse
  match s.pending with
  | some b =>
    if b.delim == m.delim then
      let tight := b.tight && !s.gap && !body.separated
      { s with pending := some { b with tight, items := blocks :: b.items }, gap := body.gap }
    else fresh s m body blocks
  | none => fresh s m body blocks
where
  fresh (s : Sequence) (m : Marker) (body : Sequence) (blocks : List Block) : Sequence :=
    { done := s.finish, pending := some ⟨m.delim, m.start, !body.separated, [blocks]⟩
      seen := true, separated := s.separated || (s.seen && s.gap), gap := body.gap }

/-- The inherited attributes of one block-sequence nonterminal. -/
structure Input where
  path : Path
  idx : Nat
  first : Option Line
  deriving Inhabited, Repr

/-- Synthesized attributes and the cursor of the next unread line. -/
structure Cursor where
  seq : Sequence
  pos : Nat
  refs : Refs
  deriving Inhabited

def Input.beginAt (input : Input) (refs : Refs) : Cursor := ⟨{}, input.idx, refs⟩

/-- A single production either ends this level, emits a leaf, or calls a
nested sequence with a continuation that consumes its synthesized attributes. -/
inductive Instruction where
  | stop
  | advance (next : Cursor)
  | push (child : Input) (resume : Cursor → Cursor)

def Input.emptyItem (input : Input) : Bool :=
  match input.path.back?, input.first with
  | some (.item _), some l => l.blank
  | _, _ => false

def Input.current (input : Input) (src : Source) (pos : Nat) : View :=
  match input.first with
  | some l => if pos == input.idx then ⟨l, none⟩ else view input.path src[pos]!
  | none => view input.path src[pos]!

def emitLiteral (kind : Literal) (src : Source) (path : Path) (l : Line) (c : Cursor) :
    Instruction :=
  let (node, stop) := literal kind src path c.pos l
  .advance ⟨c.seq.add (some node), stop, c.refs⟩

def instruction (src : Source) (input : Input) (c : Cursor) : Instruction :=
  if c.pos ≥ src.size then .stop
  else
    let v := input.current src c.pos
    if v.missing.isSome then .stop
    else
      match opening v false with
      | .blank =>
        if input.emptyItem && c.pos == input.idx + 1 then .stop
        else
          let s := if c.seq.seen then { c.seq with gap := true } else c.seq
          .advance ⟨s, c.pos + 1, c.refs⟩
      | .quote child =>
        .push ⟨input.path.push .quote, c.pos, some child⟩ fun result =>
          ⟨c.seq.add (some (.quote result.seq.finish.reverse)), result.pos, result.refs⟩
      | .item m =>
        .push ⟨input.path.push (.item m.width), c.pos, some m.body⟩ fun result =>
          ⟨c.seq.item m result.seq, result.pos, result.refs⟩
      | .thematic => .advance ⟨c.seq.add (some .thematic), c.pos + 1, c.refs⟩
      | .heading level text =>
        .advance ⟨c.seq.add (some (.heading level text)), c.pos + 1, c.refs⟩
      | .indented => emitLiteral .indented src input.path v.line c
      | .fence f => emitLiteral (.fence f) src input.path v.line c
      | .html e => emitLiteral (.html e) src input.path v.line c
      | .text | .setext _ =>
        let (node, stop, env') := paragraph src input.path c.pos v.line c.refs
        .advance ⟨c.seq.add node, stop, env'⟩

/-- Structural iteration of siblings, parameterized by the interpretation
of nested sequences. Each iteration consumes at least one physical line. -/
def drive (src : Source) (input : Input) (descend : Input → Cursor → Cursor) :
    Nat → Cursor → Cursor
  | 0, c => c
  | n+1, c =>
    match instruction src input c with
    | .stop => c
    | .advance next => drive src input descend n next
    | .push child resume =>
      let body := descend child (child.beginAt c.refs)
      drive src input descend n (resume body)

/-- A descent opens a fresh container on a source marker. The number of
marker characters in a document is bounded by its length. -/
def run (src : Source) (input : Input) : Nat → Nat → Cursor → Cursor
  | 0, _, c => c
  | d+1, n, c =>
    drive src input (fun child => run src child d (src.size - child.idx)) n c

def sequence (src : Source) (path : Path) (idx : Nat) (first : Option Line)
    (env : Refs) (depth : Nat) : Sequence × Nat × Refs :=
  let input := Input.mk path idx first
  let result := run src input depth (src.size - idx) (input.beginAt env)
  (result.seq, result.pos, result.refs)

/-- Physical lines, without an implicit blank line after the last LF. -/
def splitLines : Chars → Chars → Source → Source
  | [], line, acc => if line.isEmpty then acc else acc.push line.reverse
  | c :: cs, line, acc =>
    if c == '\n' then splitLines cs [] (acc.push line.reverse)
    else splitLines cs (c :: line) acc

def splitSource (src : String) : Source := splitLines src.toList [] #[]

end CM.BlockGrammar

namespace CM

/-- The block phase takes normalized Unicode source (LF, no NUL). -/
def blocks (src : String) : List Block × Refs :=
  let data := BlockGrammar.splitSource src
  let (s, _, refs) := BlockGrammar.sequence data #[] 0 none {} (src.length + 1)
  (s.finish.reverse, refs)

end CM
