import CM.PageRules

/-! Search for a canonical leftmost derivation. No tree is returned here.
The entire certificate is rechecked against the original projected input.
Only the fence width comparison is needed *during* search as well. -/
namespace CM.PageIG
open BlockGrammar

def pads (s : Chars) : Cert := s.map (pad1 ∘ tok) ++ [pad0]
def chars (s : Chars) : Cert := s.map (char1 ∘ tok) ++ [text0]

structure Head where
  scope : Cert
  gap : Chars
  body : Chars

def Head.lead (h : Head) := h.scope ++ pads h.gap

/-- The inner view can contain virtual spaces after tab expansion. Recover
the actual characters from the line by matching its nonwhite suffix. -/
def headAt (src : Source) (path : Path) (births : List Nat) (i : Nat) (l : Line) : Head := Id.run do
  let body := l.chars.dropWhile space
  let mut rest := src[i]!.take (src[i]!.length - body.length)
  let mut pops := []
  let mut parts := #[]
  for (f,born) in path.toList.zip births do
    let body' := rest.dropWhile space
    match f with
    | .quote =>
      if body'.head? == some '>' then
        pops := quoteMark :: pops
        parts := parts ++ (pads (rest.takeWhile space)).toArray
        rest := body'.drop 1
      else pops := liftPath .quote :: pops
    | .item _ =>
      if i == born then
        pops := itemMark :: pops
        parts := parts ++ (pads (rest.takeWhile space)).toArray
        let n := (body'.takeWhile Char.isDigit).length
        let ch := tok ((body'.drop n).headD ' ')
        parts := parts.push (if n == 0 then bullet ch else ordered ch n)
        rest := body'.drop (n+1)
      else pops := liftPath .item :: pops
  return ⟨pops ++ [bottom] ++ parts.toList, rest, body⟩

def prose (src : Source) (path : Path) (births : List Nat) (pos stop : Nat)
    (h : Head) (skip : Nat := 0) : Cert := Id.run do
  let mut out := (h.lead ++ chars (h.body.drop skip)).toArray
  for i in [pos+1:stop] do
    let hh := headAt src path births i (view path src[i]!).line
    out := out ++ (moreLine :: hh.scope ++ chars (hh.gap ++ hh.body)).toArray
  return (out.push endLines).toList

def theme (h : Head) (c : Tok) : Cert :=
  let a := h.body.drop 1
  let b := (a.dropWhile space).drop 1
  let rest := (b.dropWhile space).drop 1
  h.lead ++ pads (a.takeWhile space) ++ pads (b.takeWhile space) ++
    rest.map (themeStep c ∘ tok) ++ [themeEnd c]

def openingCert (h : Head) (c : Tok) (n : Nat) : Cert :=
  let info := h.body.drop n
  h.lead ++ [seed c] ++ (List.range n).flatMap (fun i => [grow c (min 3 i), add c (min 3 i)]) ++
    [openEnd c] ++ (if c == .back || info.isEmpty then info.map (info1 c ∘ tok) ++ [info0 c]
                    else info1 c (tok (info.headD ' ')) :: chars (info.drop 1))

def shortCert (c : Tok) (m : Nat) := List.replicate m (short1 c) ++ [short0 c]
def longCert (c : Tok) (n m : Nat) :=
  List.replicate n (long1 c) ++ [long0 c] ++ List.replicate (m-n) (same1 c) ++ [same0 c]

def fits (c : Tok) (n m : Nat) : Bool :=
  grammar.checkFrom (shortCert c m) [.inl (.short c,List.replicate n Flag.mark ++ [.base])]
    (List.replicate m c)

def nonCandidate (c : Tok) (m : Nat) (tail : Chars) : Cert :=
  let init := List.replicate m (otherNext c)
  let hd := tail.headD ' '
  if space hd then
    let body := tail.dropWhile space
    init ++ [gapStart c (tok hd)] ++ pads ((tail.drop 1).takeWhile space) ++
      [gapEnd c (tok (body.headD ' '))] ++ chars (body.drop 1)
  else init ++ [otherEnd c (tok hd)] ++ chars (tail.drop 1)

def deepCert (h : Head) : Cert :=
  let rev := h.gap.reverse
  if rev.contains '\t' then
    pads ((rev.dropWhile (· != '\t')).drop 1).reverse ++ [deepTab] ++
      chars ((rev.takeWhile (· != '\t')).reverse ++ h.body)
  else pads (h.gap.take (h.gap.length - 4)) ++ [deep4] ++ chars h.body

/-- The successful short derivation permits another row. A failed short
derivation requires a successful long derivation in the final certificate. -/
def fenced (src : Source) (path : Path) (births : List Nat) (pos : Nat) (h : Head)
    (f : Fence) : Nat × Cert := Id.run do
  let c := tok f.tick
  let mut out := (openingCert h c f.width).toArray
  let unwind := List.replicate f.width (liftPath .mark) ++ [liftPath .base]
  let mut stop := pos + 1
  for i in [pos+1:src.size] do
    let row := view path src[i]!
    if row.missing.isSome then break
    let a := headAt src path births i row.line
    let m := (a.body.takeWhile (· == f.tick)).length
    let tail := a.body.drop m
    stop := i + 1
    if !tail.all space then
      out := out ++ (content c :: unwind ++ a.lead ++ nonCandidate c m tail).toArray
    else if !a.body.isEmpty && space ((row.line.strip 3).chars.headD 'x') then
      out := out ++ (deepLine c :: unwind ++ a.scope ++ deepCert a).toArray
    else if fits c f.width m then
      out := out ++ (candidate c false :: unwind ++ a.lead ++ shortCert c m ++ pads tail).toArray
    else
      return (stop, out.toList ++ (candidate c true :: unwind ++ a.lead ++
        longCert c f.width m ++ pads tail))
  return (stop, (out.push (unclosed c)).toList)

def leaf (src : Source) (path : Path) (births : List Nat) (p : Nat) (l : Line)
    (op : Opening) : K × Nat × Cert := Id.run do
  let h := headAt src path births p l
  match op with
  | .blank => return (.blank,p+1,h.lead)
  | .heading .. => return (.atx,p+1,h.lead ++ chars (h.body.drop 1))
  | .thematic =>
    let c := tok (h.body.headD ' ')
    return (.thematic c,p+1,theme h c)
  | .fence f => return (.fence (tok f.tick), fenced src path births p h f)
  | .html e =>
    let stop := (literal (.html e) src path p l).2
    return (.html,stop,prose src path births p stop h 1)
  | .indented =>
    let stop := (literal .indented src path p l).2
    return (.indented,stop,prose src path births p stop h)
  | _ =>
    let (node, stop, _) := paragraph src path p l {}
    match node with
    | some (.heading n _) =>
      let a := headAt src path births (stop-1) (view path src[stop-1]!).line
      let c := if n == 2 then Tok.dash else Tok.eq
      let count := (a.body.takeWhile fun ch => tok ch == c).length
      return (.setext (n == 2),stop,prose src path births p (stop-1) h ++
        a.lead ++ [underline c] ++ List.replicate (count-1) (same1 c) ++
        [same0 c] ++ pads (a.body.drop count))
    | none => return (.defn,stop,prose src path births p stop h 1)
    | _ => return (.text,stop,prose src path births p stop h)

def plan (src : Source) (input : Input) (births : List Nat) : Nat → Nat × Cert
  | 0 => (input.idx, [])
  | d+1 => Id.run do
    let mut pos := input.idx
    let mut cert : Array R := #[]
    for _ in [input.idx:src.size] do
      if pos ≥ src.size then break
      let row := input.current src pos
      if row.missing.isSome then break
      let op := opening row false
      if let .blank := op then
        if input.emptyItem && pos == input.idx + 1 then break
      let (k,stop,steps) := match op with
        | .quote l => (K.quote, plan src ⟨input.path.push .quote,pos,some l⟩ (births ++ [pos]) d)
        | .item m => (K.item, plan src ⟨input.path.push (.item m.width),pos,some m.body⟩ (births ++ [pos]) d)
        | _ => leaf src input.path births pos row.line op
      cert := ((cert.push (next k)).push (blockRule k)) ++ steps.toArray
      pos := stop
    return (pos,(cert.push done).toList)

def certificate (src : Source) : Cert :=
  let depth := src.foldl (fun n cs => n + cs.length) 1
  start :: (plan src ⟨#[],0,none⟩ [] depth).2

end CM.PageIG
