import CM.Transducer.CommonMark
import CM.Sync.Document
import Lean.Data.Json

/-! One row per original scalar. The optional full output also contains
the two remaining finite tracks, with exactly the same number of rows. -/
namespace SyncCLI
open CM.Sync Lean

private def label {α : Type} [Repr α] (x : α) := ((reprStr x).splitOn ".").getLast!

private def symbol : TreeCodec.Symbol → Json
  | .tag k => .arr #[.str "tag", .str (label k)]
  | .glyph c => .arr #[.str "glyph", .str (String.singleton c)]
  | .binding k => .arr #[.str "binding", .str k.val]
  | .edge (b,k) => .arr #[.str (if b then "open" else "close"), .str (label k)]

private def record (w : Word) (full : Bool) : Json :=
  let rows := w.toArray
  let mode := if rows.any (·.2.2.1) then "replay" else "direct"
  let cells := rows.map fun (c,r,_,_) =>
    Json.arr #[.str (String.singleton c),.str (label r)]
  let base := [("mode",Json.str mode),("cells",Json.arr cells)]
  if !full then Json.mkObj base else
    let replay := rows.map fun (_,_,flag,_) => Json.bool flag
    let packets := rows.map fun (_,_,_,packet) => Json.arr (packet.data.toArray.map symbol)
    Json.mkObj (("replay",.arr replay)::("packets",.arr packets)::base)

private inductive Output where
  | cells (full : Bool)
  | tree
  | html (requireDirect : Bool)

/-- Both rendering modes pass through the synchronized representation. -/
private def output (format : Output) (s : String) : Except String Json := do
  let w := align s.toList (CM.Transducer.execute s)
  let decode := fun (t : Word) =>
    if (payload t).any (fun p => p.1) then some (CM.Transducer.execute (String.mk (source t)))
    else direct t
  match format with
  | .cells full => return record w full
  | .tree =>
    let some d := decode w | throw "Cannot reconstruct the syntax tree"
    return .str (reprStr d)
  | .html requireDirect =>
    let some d := (if requireDirect then direct w else decode w)
      | throw "Cannot reconstruct the syntax tree in the selected mode"
    return .str (CM.Html.render (CM.Surface.interpret d))

private def hex4 (xs : List Char) : Option Nat := do
  let mut n := 0
  for c in xs do
    let d := if c.isDigit then c.toNat - '0'.toNat
             else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87
             else 16
    guard (d < 16)
    n := 16*n + d
  return n

/-- Join pairs of escaped UTF-16 code units for Lean 4.19's JSON parser.
Backslashes that have themselves been escaped stay literal. -/
private def scalarEscapes : List Char → String → String
  | [], s => s
  | '\\' :: '\\' :: cs, s => scalarEscapes cs (s ++ "\\\\")
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: cs, s =>
    let high := (hex4 [a,b,c,d]).getD 0
    let low := (hex4 [e,f,g,h]).getD 0
    if 0xD800 ≤ high && high < 0xDC00 && 0xDC00 ≤ low && low < 0xE000 then
      scalarEscapes cs (s.push (Char.ofNat (0x10000 + (high-0xD800)*1024 + (low-0xDC00))))
    else scalarEscapes ('\\' :: 'u' :: e :: f :: g :: h :: cs) (s ++ "\\u" ++ String.mk [a,b,c,d])
  | c :: cs, s => scalarEscapes cs (s.push c)

private def readAll (input : IO.FS.Stream) : IO String := do
  let mut s := ""
  repeat
    let line ← input.getLine
    if line.isEmpty then return s
    s := s ++ line
  return s

private def options : List String → Option (Output × Bool)
  | [] => some (.cells false,false)
  | ["--full"] => some (.cells true,false)
  | ["--tree"] => some (.tree,false)
  | ["--html"] => some (.html false,false)
  | ["--direct-html"] => some (.html true,false)
  | ["--jsonl"] => some (.cells false,true)
  | ["--full-jsonl"] => some (.cells true,true)
  | ["--html-jsonl"] => some (.html false,true)
  | ["--direct-html-jsonl"] => some (.html true,true)
  | _ => none

def run (args : List String) : IO UInt32 := do
  let some (fmt,batch) := options args
    | IO.eprintln "usage: cmsync [--full | --tree | --html | --direct-html | --jsonl | --full-jsonl | --html-jsonl | --direct-html-jsonl] < input"
      return 2
  let stdin ← IO.getStdin
  if batch then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let .ok s := (Json.parse (scalarEscapes line.toList "")).bind Json.getStr?
        | IO.eprintln "Expected one JSON string per line"; return 2
      match output fmt s with
      | .ok json => IO.println json.compress
      | .error msg => IO.eprintln msg; return 1
  else
    match output fmt (← readAll stdin) with
    | .ok (.str text) => IO.print text
    | .ok json => IO.println json.compress
    | .error msg => IO.eprintln msg; return 1
  return 0

end SyncCLI

def main := SyncCLI.run
