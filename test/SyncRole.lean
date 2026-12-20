import CM.Sync.Role
import Lean.Data.Json

/-! The length guarantee is proved even for arbitrary intervals. These
checks exercise the separate question of which role each scalar receives. -/

namespace CM.Sync.RoleTest

private def cases : List (String × List Role) := [
  ("", []),
  ("α\x00🌍", [.text,.text,.text]),
  ("&bogus; \\X", List.replicate 10 .text),
  ("\\* &#42;", [.escape,.escape,.text] ++ List.replicate 5 .entity),
  ("**a** [b](u)", [.strongOpen,.strongOpen,.text,.strongClose,.strongClose,.text,
     .linkOpen,.text,.linkClose,.targetOpen,.target,.targetClose]),
  ("***a***", [.emphOpen,.strongOpen,.strongOpen,.text,.strongClose,.strongClose,.emphClose]),
  ("*[a*]", [.emphOpen,.text,.text,.emphClose,.text]),
  ("*[a*](p)", [.stray,.linkOpen,.text,.stray,.linkClose,.targetOpen,.target,.targetClose]),
  ("![a](p)", [.imageBang,.linkOpen,.text,.linkClose,.targetOpen,.target,.targetClose]),
  ("[x]: p\n\n[x][x]", List.replicate 7 .definition ++
    [.plain,.refOpen,.text,.refClose,.keyOpen,.keyText,.keyClose]),
  ("# あ", [.heading,.plain,.text]),
  ("1. a\n2. b", [.ordered,.ordered,.plain,.text,.plain,.ordered,.ordered,.plain,.text]),
  ("> - x\r\n>   y", [.quote,.plain,.bullet,.plain,.text,.softBreak,.softBreak,
    .quote,.plain,.plain,.plain,.text]),
  ("``a`b``", [.codeOpen,.codeOpen,.codeText,.codeText,.codeText,.codeClose,.codeClose]),
  ("~~~f\n~~\n~~~", [.fenceOpen,.fenceOpen,.fenceOpen,.fenceInfo,.codeBlock,
    .codeBlock,.codeBlock,.codeBlock,.fenceClose,.fenceClose,.fenceClose]),
  ("~~~\n    ~~~", List.replicate 3 .fenceOpen ++ List.replicate 8 .codeBlock),
  ("> ~~~\r\n> ~~~", [.quote,.plain,.fenceOpen,.fenceOpen,.fenceOpen,.codeBlock,
    .codeBlock,.quote,.codeBlock,.fenceClose,.fenceClose,.fenceClose]),
  ("    ~~~", List.replicate 7 .codeBlock)
]

private def classify (s : String) := roles s (Surface.parse s)

def run : IO Unit := do
  for (s,want) in cases do
    let got := classify s
    unless got == want do
      throw (IO.userError s!"roles on {repr s}\nexpected {repr want}\nreceived {repr got}")
  let file ← IO.FS.readFile "test/spec.json"
  let docs ← IO.ofExcept (Lean.Json.parse file >>= Lean.Json.getArr?)
  unless docs.size == 652 do throw (IO.userError "expected 652 examples")
  let mut missing := allRoles
  let mut chars := 0
  for doc in docs do
    let s ← IO.ofExcept (doc.getObjValAs? String "markdown")
    let rs := classify s
    unless rs.length == s.toList.length do throw (IO.userError s!"role count {repr s}")
    chars := chars + rs.length
    for r in rs do missing := missing.erase r
  unless missing.isEmpty do throw (IO.userError s!"roles not exercised by spec: {repr missing}")
  IO.println s!"Roles | {cases.length} exact, {docs.size} spec, {chars} scalars, {allRoles.length} roles"

end CM.Sync.RoleTest

def main : IO Unit := CM.Sync.RoleTest.run
