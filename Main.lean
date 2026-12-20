import CM.Transducer.CommonMark
import CM.Surface.Interpret
import CM.Trace
import CM.PageIG
import CM.Whole.Pool
import Lean.Data.Json

open Lean

private def readSource (stdin : IO.FS.Stream) : IO String := do
  let mut src := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    src := src ++ line
  return src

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

private def parseDocument (src : String) : CM.Document :=
  CM.Surface.interpret (CM.Transducer.execute src)

/-- A JSON array of tagged letters. Source characters, AST characters
and structural tags are disjoint even for control characters. -/
private def letter : CM.Whole.Sym → Json
  | .inl c => .str ("s:" ++ String.singleton c)
  | .inr (.glyph c) => .str ("c:" ++ String.singleton c)
  | .inr (.tag t) => .str ("t:" ++ ((reprStr t).splitOn ".").getLast!)

def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  match args with
  | ["--jsonl"] =>
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let .ok src := (Json.parse (scalarEscapes line.toList "")).bind Json.getStr?
        | IO.eprintln "Expected JSON strings, one per line"; return 2
      IO.println (Json.str (CM.Html.render (parseDocument src))).compress
  | ["--attr-trace"] => IO.println (CM.Trace.explain (← readSource stdin))
  | ["--attr-rules"] => IO.println CM.Trace.inventory
  | ["--rules"] =>
    IO.println (repr CM.PageIG.grammar)
    IO.println (repr CM.SpanIG.grammar)
  | ["--trace"] =>
    let src ← readSource stdin
    let some (doc,bn,ins) := CM.PageIG.analyze src
      | IO.eprintln "invalid derivation"; return 1
    let data := CM.PageIG.source src
    let cert := CM.PageIG.certificate data
    IO.println s!"checked {bn} block and {ins} inline productions"
    IO.println (repr (CM.PageIG.tape data))
    IO.println (repr cert)
    IO.println (repr (CM.PageIG.events cert))
    IO.println (repr doc)
  | ["--syntax"] | ["--shared-syntax"] =>
    let src ← readSource stdin
    let d := CM.Transducer.execute src
    let env := CM.Whole.References.collect {} d.definitions
    let doc := d.trees.map (CM.Surface.evalTree env)
    let tree := if args == ["--shared-syntax"] then
        CM.Whole.Sharing.forest (CM.Whole.Sharing.pack env) doc
      else doc
    let w := CM.Whole.encode src.toList tree
    IO.println (Json.arr (w.toArray.map letter)).compress
  | ["--ast"] => IO.println (repr (parseDocument (← readSource stdin)))
  | [] => IO.print (CM.Html.render (parseDocument (← readSource stdin)))
  | _ => IO.eprintln "usage: cm [--ast | --syntax | --shared-syntax | --trace | --rules | --jsonl | --attr-trace | --attr-rules] < input.md"; return 2
  return 0
