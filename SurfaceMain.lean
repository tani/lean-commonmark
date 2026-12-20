import CM.Transducer.CommonMark
import CM.Surface.Annotation
import Lean.Data.Json

/-! Syntax and HTML both start with the executable DSL. -/
open CM.Surface Lean

private def hex4 (xs : List Char) : Option Nat := do
  guard (xs.length == 4)
  let mut n := 0
  for c in xs do
    let d := if c.isDigit then c.toNat - '0'.toNat
             else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87
             else 16
    guard (d < 16)
    n := 16*n + d
  return n

/-- Lean 4.19's JSON parser reads surrogate escapes separately. Join adjacent
high/low escapes before parsing. An escaped backslash stays escaped. -/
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

private def name (k : Kind) : String :=
  ((reprStr k).splitOn ".").getLast!

private def angle (t : Tag) : String :=
  let (b,k) := t.elim (fun b => (b,Kind.definition)) id
  "<" ++ (if b then "" else "/") ++ name k ++ ">"

private def annotated (s : String) : Word :=
  let d := CM.Transducer.execute s
  encode s.toList d (positions s d)

private def wire (s : String) : Json :=
  Json.arr ((annotated s).toArray.map fun
    | .inl c => .str (String.singleton c)
    | .inr t => .str (angle t))

private def pretty (s : String) : String :=
  (annotated s).foldl (fun buf t =>
    t.elim (fun c => buf.push c) (fun k => buf ++ angle k)) ""

private def render (s : String) := CM.Html.render (interpret (CM.Transducer.execute s))

private def readAll (input : IO.FS.Stream) : IO String := do
  let mut s := ""
  repeat
    let chunk ← input.getLine
    if chunk.isEmpty then return s
    s := s ++ chunk
  return s

def main (args : List String) : IO UInt32 := do
  let input ← IO.getStdin
  match args with
  | ["--jsonl"] | ["--html-jsonl"] =>
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      let .ok s := (Json.parse (scalarEscapes line.toList "")).bind Json.getStr?
        | IO.eprintln "Expected one input string per line"; return 2
      let out := if args == ["--jsonl"] then wire s else .str (render s)
      IO.println out.compress
  | [] => IO.println (wire (← readAll input)).compress
  | ["--pretty"] => IO.print (pretty (← readAll input))
  | ["--tree"] => IO.println (repr (CM.Transducer.execute (← readAll input)))
  | ["--html"] => IO.print (render (← readAll input))
  | _ =>
    IO.eprintln "usage: surface [--tree | --pretty | --html | --jsonl | --html-jsonl] < input.md"
    return 2
  return 0
