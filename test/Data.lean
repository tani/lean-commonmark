import CM.Data

/-!
Run via `python3 scripts/tables.py /usr/share/unicode --check`.
A line is emitted only for a positive membership result or nonidentity fold.
The independent expected results are computed from the UCD by the script.
-/
open CM

private def points (s : String) : String :=
  String.intercalate "," (s.toList.map (fun c => toString c.toNat))

def main : IO Unit := do
  for n in [:0x110000] do
    if n < 0xD800 || n > 0xDFFF then
      let c := Char.ofNat n
      let s := String.singleton c
      if unicodeSpace c then IO.println s!"Z {n}"
      if unicodePunct c then IO.println s!"P {n}"
      let f := caseFold s
      if f != s then IO.println s!"F {n}:{points f}"
  for row in Tables.names.splitOn " " do
    let [k, _] := row.splitOn ":" | throw (IO.userError "invalid name table")
    let some (s, cs) := entity ("&" ++ k ++ ";end").toList | throw (IO.userError s!"missing {k}")
    unless String.mk cs == "end" do throw (IO.userError s!"invalid suffix after {k}")
    IO.println s!"E {k}:{points s}"
  for (input, expected) in [
      ("&#0000035;","#"), ("&#x000023;","#"),
      ("&#X10FFFF;",String.singleton (Char.ofNat 0x10FFFF)),
      ("&#xD800;","�"), ("&#x110000;","�"), ("&#9999999;","�"), ("&#0;","�"),
      ("&#00000035;","&#00000035;"), ("&#x0000023;","&#x0000023;"),
      ("&amp;amp;","&amp;"), ("&bsol;*","\\*"), ("\\&amp;","&amp;"), ("\\\\&amp;","\\&"),
      ("&#x;","&#x;"), ("&#;","&#;"), ("&AMP","&AMP"), ("&AMP;","&")] do
    unless unescape input == expected do
      throw (IO.userError s!"{input}: got {unescape input}, expected {expected}")
