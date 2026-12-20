import CM.Lex

namespace CM
namespace InlineGrammar

/-! Inline productions. An unresolved delimiter keeps both its original width
    (for the mod-3 condition) and its residual width (for reduction).
    A successful link closes a scope before any delimiter just outside it
    can consume markers belonging to its children. -/

structure Delim where
  marker : Char
  width : Nat
  left : Nat
  opens : Bool
  closes : Bool
  deriving Repr

def flank (prev next : Char) : Bool :=
  !unicodeSpace next &&
    (!unicodePunct next || unicodeSpace prev || unicodePunct prev)

def delimiter (prev marker next : Char) (n : Nat) : Delim :=
  let l := flank prev next
  let r := flank next prev
  ⟨marker, n, n, l && (marker == '*' || !r || unicodePunct prev),
                  r && (marker == '*' || !l || unicodePunct next)⟩

def compatible (a b : Delim) : Bool :=
  a.opens && b.closes && a.marker == b.marker &&
  (!(a.closes || b.opens) || (a.width + b.width) % 3 != 0 ||
    (a.width % 3 == 0 && b.width % 3 == 0))

inductive Item where
  | node (v : Inline)
  | run (d : Delim)
  deriving Repr

def yieldNode : Item → Inline
  | .node v => v
  | .run d => .text (String.mk (List.replicate d.left d.marker))

abbrev Stack := List Item

/-- The stack is in reverse order; a successful search literalizes any
    unmatched markers lying strictly inside the new constituent. -/
def nearest (close : Delim) (body : List Inline) : Stack →
    Option (Delim × List Inline × Stack)
  | [] => none
  | .run d :: tail =>
      if compatible d close then some (d, body, tail)
      else nearest close (yieldNode (.run d) :: body) tail
  | .node v :: tail => nearest close (v :: body) tail

def pairRules : List (Rule (Delim × Delim) Bool) := [
  rule "Strong → run[≥2] Inlines run[≥2]" fun (a,b) =>
    if a.left ≥ 2 && b.left ≥ 2 then some true else none,
  rule "Emph → run[≥1] Inlines run[≥1]" fun (a,b) =>
    if a.left ≥ 1 && b.left ≥ 1 then some false else none
]

def closeRun (s : Stack) (d : Delim) : Stack :=
  match nearest d [] s with
  | none => .run d :: s
  | some (op, body, rest) =>
    match derive pairRules (op, d) with
    | none => .run d :: s
    | some double =>
      let n := if double then 2 else 1
      let rest := if op.left > n then .run { op with left := op.left - n } :: rest else rest
      let rest := .node (if double then .strong body else .emph body) :: rest
      if d.left > n then closeRun rest { d with left := d.left - n }
      else rest
termination_by d.left
decreasing_by
  split <;> omega

def reduceItem (s : Stack) (t : Item) : Stack :=
  match t with
  | .run d => if d.closes then closeRun s d else t :: s
  | _ => t :: s

/-- Input stack is newest-first. Reduce delimiters from left to right,
    then restore document order. -/
def resolve (items : Stack) : List Inline :=
  (items.reverse.foldl reduceItem []).foldl (fun out t => yieldNode t :: out) []

/- Code spans. A run can be tested for width equality only on its right
   boundary. During the scan, `rev` contains the entire reversed candidate
   including any pending closing backticks. -/
def seekTicks (width n : Nat) (rev : Chars) : Chars → Option (Chars × Chars)
  | [] => if n == width then some ((rev.drop n).reverse, []) else none
  | c :: cs =>
    if c == '\x60' then seekTicks width (n+1) (c :: rev) cs
    else if n == width then some ((rev.drop n).reverse, c :: cs)
    else seekTicks width 0 ((if c == '\n' then ' ' else c) :: rev) cs

def normalizeCode (cs : Chars) : String :=
  if cs.head? == some ' ' && cs.getLast? == some ' ' && cs.any (· != ' ')
  then String.mk cs.tail.dropLast else String.mk cs

/-- A snapshot of the unresolved bracket. `raw` starts at the left bracket.
    Increasing the epoch invalidates all older link openers in O(1), but
    leaves every image opener active. -/
structure Bracket where
  raw : Chars
  index : Nat
  image : Bool
  epoch : Nat
  deriving Repr

structure State where
  refs : Refs
  rest : Chars
  prev : Char := '\n'
  items : Stack := []
  height : Nat := 0
  brackets : List Bracket := []
  epoch : Nat := 0

def State.emit (s : State) (prev : Char) (rest : Chars) (v : Inline) : State :=
  { s with rest, prev, items := .node v :: s.items, height := s.height + 1 }

def escapeRule (s : State) : Option State := do
  let '\\' :: c :: tail := s.rest | none
  if c == '\n' then
    return s.emit c (tail.dropWhile (fun x => x == ' ' || x == '\t')) .hardBreak
  else
    guard (asciiPunct c)
    return s.emit c tail (.text (String.singleton c))

def entityRule (s : State) : Option State := do
  let '&' :: _ := s.rest | none
  let (v, rest) ← entity s.rest
  return s.emit ';' rest (.text v)

def codeRule (s : State) : Option State := do
  let '\x60' :: _ := s.rest | none
  let (ticks, rest) := s.rest.span (· == '\x60')
  match seekTicks ticks.length 0 [] rest with
  | some (inside, tail) => return s.emit '\x60' tail (.code (normalizeCode inside))
  | none => return s.emit '\x60' rest (.text (String.mk ticks))

def autoRule (s : State) : Option State := do
  let '<' :: _ := s.rest | none
  let (target, display, rest) ← autolink s.rest
  -- In the reference parsers autolinks form their own syntactic category.
  -- Only a successful bracketed link invalidates surrounding link openers.
  return s.emit '>' rest (.link target [.text display])

def htmlRule (s : State) : Option State := do
  let '<' :: _ := s.rest | none
  let (raw, rest) ← rawHtml s.rest
  return s.emit '>' rest (.raw raw)

def delimiterRule (s : State) : Option State := do
  let c :: _ := s.rest | none
  guard (c == '*' || c == '_')
  let (markers, tail) := s.rest.span (· == c)
  let d := delimiter s.prev c (tail.headD '\n') markers.length
  return { s with rest := tail, prev := c, items := .run d :: s.items, height := s.height + 1 }

def openBracket (image : Bool) (s : State) : Option State := do
  let '[' :: rest := (if image then s.rest.tail else s.rest) | none
  guard (!image || s.rest.head? == some '!')
  let b : Bracket := ⟨'[' :: rest, s.height, image, s.epoch⟩
  return { s.emit '[' rest (.text (if image then "![" else "[")) with
             brackets := b :: s.brackets }

structure LinkEnv where
  refs : Refs
  raw : Chars
  after : Chars

def reference (e : LinkEnv) : Option (Target × Chars) := do
  if let some (key, tail) := label e.after then
    -- A syntactically valid second label blocks the shortcut, even when
    -- its key is absent from the definitions.
    let target ← e.refs[key]?
    return (target, tail)
  else
    let (key, tail) ← label e.raw
    guard (tail == e.after)
    let target ← e.refs[key]?
    match e.after with
    | '[' :: ']' :: xs => return (target, xs)
    | _ => return (target, e.after)

def linkRules : List (Rule LinkEnv (Target × Chars × Char)) := [
  rule "Direct → ( Destination? Title? )" fun e => do
    let (dest, tail) ← inlineTarget e.after
    return (dest, tail, ')'),
  rule "Reference → Label | [] | ε" fun e => do
    let (dest, tail) ← reference e
    return (dest, tail, ']')
]

def closeBracket (s : State) : Option State := do
  let ']' :: after := s.rest | none
  let b :: older := s.brackets | none
  let s := { s with brackets := older }
  let literal := s.emit ']' after (.text "]")
  if !b.image && b.epoch != s.epoch then return literal
  else
    let some (dest, tail, prev) := derive linkRules ⟨s.refs, b.raw, after⟩ | return literal
    let count := s.height - b.index
    let body := resolve (s.items.take (count - 1))
    let v := if b.image then Inline.image dest body else Inline.link dest body
    return { s with
      rest := tail, prev, items := .node v :: s.items.drop count, height := b.index + 1
      epoch := if b.image then s.epoch else s.epoch + 1 }

def breakRule (s : State) : Option State := do
  let (spaces, tail) := s.rest.span (· == ' ')
  let '\n' :: rest := tail | none
  let rest := rest.dropWhile (fun c => c == ' ' || c == '\t')
  return s.emit '\n' rest (if spaces.length ≥ 2 then .hardBreak else .softBreak)

def textRule (s : State) : Option State := do
  let c :: tail := s.rest | none
  -- Break has already declined the entire space run. Consume it once.
  let regular := fun (x : Char) =>
    !['\\', '\x60', '&', '<', '*', '_', '!', '[', ']', '\n', ' '].contains x
  let p := if c == ' ' && tail.head? == some ' ' then (· == ' ') else regular
  let (more, rest) := tail.span p
  return s.emit (more.getLastD c) rest (.text (String.mk (c :: more)))

def productions : List (Rule State State) := [
  rule "Escape → \\ (ASCIIPunctuation | LF)" escapeRule,
  rule "CharacterReference → & Entity ;" entityRule,
  rule "CodeSpan → Ticks[n] Raw Ticks[n] | Ticks[n]" codeRule,
  rule "Autolink → < (URI | Email) >" autoRule,
  rule "RawHTML → Tag | Comment | PI | Declaration | CDATA" htmlRule,
  rule "Delimiter → *⁺ | _⁺" delimiterRule,
  rule "ImageStart → ![" (openBracket true),
  rule "LinkStart → [" (openBracket false),
  rule "Close → ] Target?" closeBracket,
  rule "Break → Space* LF Indent" breakRule,
  rule "Text → SpaceRun | Char Ordinary*" textRule
]

/-- Every successful step consumes at least one character. The measure is
    the initial number of code points, independent of nesting depth. -/
def scan : Nat → State → State
  | 0, s => s
  | n+1, s =>
    match derive productions s with
    | none => s
    | some next => scan n next

end InlineGrammar

def inlines (refs : Refs) (src : String) : List Inline :=
  let init : InlineGrammar.State := { refs, rest := src.toList }
  InlineGrammar.resolve (InlineGrammar.scan src.length init).items

end CM

