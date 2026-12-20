import CM.Transducer.CommonMark
import CM.Surface.Interpret
import CM.IGSearch
import CM.LiteralIG
import CM.MultiIG
import CM.SpanIG
import CM.PageIG
import CM.Parser
import Lean.Data.Json

/-!
Independent checks for the index stack and the integration layer. The page
test compares syntax trees before HTML rendering. Input is supplied by
scripts/indexed_checks.py. These checks contain no expected HTML strings.
-/
open CM Lean

private def requireCheck (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

/-- Exercise underflow at the beginning, middle and end of a sequence,
as well as input/derivation tampering. Malformed certificates need only be
rejected as particular derivations, even if the word has a valid parse. -/
private def stackChecks : IO Unit := do
  let mut valid := 0
  let mut invalid := 0
  let mut corrupt := 0
  for layout in [MultiIG.rawLayout, MultiIG.taggedLayout] do
    let g := MultiIG.grammar layout
    for n in [0:13] do
      for m in [0:15] do
        for ms in [[m], [m,0,1], [0,m,0], [1,0,m], [m,m,m]] do
          let w := MultiIG.spell layout n ms
          let cert := MultiIG.cert layout n ms
          let ok := n ≥ 3 && ms.all (· < n)
          requireCheck (g.check cert w == ok) s!"stack mismatch at n={n}, ms={ms}"
          if ok then valid := valid + 1 else invalid := invalid + 1
    for n in [3,4,7,15,31] do
      for ms in [[], [0], [n-1], List.replicate 5 (n-1), [0,n-1,0,n-1]] do
        let w := MultiIG.spell layout n ms
        let cert := MultiIG.cert layout n ms
        requireCheck (g.check cert w) s!"positive control failed at n={n}, ms={ms}"
        valid := valid + 1
        for bad in [cert.dropLast, cert.drop 1, cert ++ cert,
                    IG.Rule.copy .start [] :: cert.tail] do
          requireCheck (!g.check bad w) s!"corrupt certificate accepted at n={n}, ms={ms}"
          corrupt := corrupt + 1
        for changed in [w.dropLast, w.drop 1, w ++ ['!'], '!' :: w] do
          requireCheck (!g.check cert changed) s!"wrong word accepted at n={n}, ms={ms}"
          corrupt := corrupt + 1
  IO.println s!"MultiIG certificates | {valid} accepted, {invalid} out-of-language and {corrupt} corrupt rejected"

/-- Juxtapose two separately derived spans by removing the first end rule.
The concatenated derivation is valid as a pure indexed grammar derivation,
but the host's prioritized reanalysis should reject these boundaries. -/
private def boundaryChecks : IO Unit := do
  let mut count := 0
  for (left,right) in [("*", "*"), ("_", "__"), ("!", "["), ("&", "amp;"),
                       ("a", "b"), ("<", "x>"), ("\\", "*")] do
    let text := left ++ right
    let some a := SpanIG.certificate {} left | throw (IO.userError "left input rejected")
    let some b := SpanIG.certificate {} right | throw (IO.userError "right input rejected")
    let joined := a.dropLast ++ b
    let raw := text.toList.map SpanIG.tokenize
    requireCheck (SpanIG.grammar.check joined raw) s!"invalid pure concatenation {repr text}"
    requireCheck (SpanIG.execute {} text joined).isNone s!"alternate split accepted {repr text}"
    requireCheck (SpanIG.parse {} text).isSome s!"canonical split rejected {repr text}"
    count := count + 1
  IO.println s!"SpanIG | {count} legal alternate splits rejected at replay, canonical splits accepted"

/-- Both single-atom derivations have the same terminal tape and length.
The attribute pass must distinguish their original spellings and suppress
the fallback text alternative whenever a higher-priority rule applies. -/
private def choiceChecks : IO Unit := do
  let mut count := 0
  for (special,plain) in [("&amp;", "&zzz;"), ("&#xAB;", "&#zAB;"),
                          ("<aa:>", "<aa?>"), ("<a@b>", "<a:b>"), ("<a-b>", "<a?b>")] do
    let some a := SpanIG.certificate {} special | throw (IO.userError "special input rejected")
    let some b := SpanIG.certificate {} plain | throw (IO.userError "plain input rejected")
    let tape := special.toList.map SpanIG.tokenize
    requireCheck (tape == plain.toList.map SpanIG.tokenize) "different projections"
    requireCheck (SpanIG.actions b == [(.text, plain.length)]) "unexpected fallback"
    requireCheck ((SpanIG.actions a).map Prod.snd == [plain.length]) "unexpected boundaries"
    requireCheck (SpanIG.grammar.check a tape && SpanIG.grammar.check b tape) "bad control"
    for (src,good,bad) in [(special,a,b), (plain,b,a)] do
      requireCheck (SpanIG.execute {} src good).isSome s!"canonical choice rejected {repr src}"
      requireCheck (SpanIG.execute {} src bad).isNone s!"wrong choice accepted {repr src}"
      count := count + 1
  IO.println s!"SpanIG | {count} wrong choices with identical projections rejected at replay"

open CM.PageIG in
/-- Force the middle rows to be body rows and the last row to close.
The same source might admit another segmentation. This check measures
the width test in the indexed productions before priority or attributes. -/
private def fenceChecks : IO Unit := do
  let mut tested := 0
  for c in [Tok.back, Tok.wave] do
    for n in [2, 3, 4, 8] do
      let row := fun len => List.replicate len c ++ [Tok.lf]
      let scope := List.replicate n (liftPath .mark) ++ [liftPath .base,bottom,pad0]
      let opener := [start, next (.fence c), blockRule (.fence c), bottom, pad0, seed c] ++
        (List.range n).flatMap (fun i => [grow c (min i 3), add c (min i 3)]) ++
        [openEnd c, info0 c]
      for m in [0, n-1, n, n+1] do
        let widths := [n-1, m, 0]
        let body := widths.flatMap fun width => [candidate c false] ++ scope ++
          List.replicate width (short1 c) ++ [short0 c, pad0]
        for k in [n-1, n, n+1] do
          let closer := [candidate c true] ++ scope ++ List.replicate (min k n) (long1 c) ++
            [long0 c] ++ List.replicate (k-n) (same1 c) ++ [same0 c, pad0, done]
          let cert := opener ++ body ++ closer
          let src := row n ++ widths.flatMap row ++ row k
          let ok := 3 ≤ n && m < n && n ≤ k
          requireCheck (grammar.check cert src == ok) s!"page fence mismatch n={n}, m={m}, k={k}"
          tested := tested + 1
  IO.println s!"PageIG | {tested} forced row assignments checked against width inequalities"

open CM.PageIG in
/-- Splicing two standalone block sequences after removing the intervening
end/start productions is legal in the finite grammar. CommonMark determines
whether the line boundary actually ends a paragraph, container or code block. -/
private def pageChoices : IO Unit := do
  let mut count := 0
  for (left,right) in [("~~~", "~~~"), ("````", "```"), ("~~~", "body"),
                       ("> # a", "> # b"), ("p", "q"), ("p", "---"),
                       ("- para", "  continued"), ("> quote", "lazy")] do
    let src := source (left ++ "\n" ++ right)
    let joined := (certificate (source left)).dropLast ++ (certificate (source right)).tail
    requireCheck (grammar.check joined (tape src)) s!"invalid page splice {repr (left,right)}"
    requireCheck (execute src joined).isNone s!"alternate page splice accepted {repr (left,right)}"
    requireCheck (execute src (certificate src)).isSome s!"canonical page rejected {repr (left,right)}"
    count := count + 1
  IO.println s!"PageIG | {count} legal alternate page splits rejected, canonical splits accepted"

/-- Tree observation used by CM.Nested.Query, computed on the indexed
document rather than on the parser used for the lower-bound proof. -/
private def cleanHead : Nat → Document → Bool
  | d+1,.list _ _ (item :: _) :: _ => cleanHead d item
  | _+1,.code _ body :: _ => body.contains 'y' && !body.contains ' '
  | _,_ => false

private def nestedChecks : IO Unit := do
  let mut total := 0
  let mut checked := 0
  for n in [0:9] do
    for k in [0:5] do
      let good := Nested.source n (List.replicate k (2*n)) (2*n)
      let cert := NestedIG.cert n k
      requireCheck (NestedIG.literal.check cert good) "generated nested certificate"
      if n ≤ 4 && k ≤ 3 then
        requireCheck ((NestedIG.literal.search cert.length good).isSome) "search missed nested witness"
        requireCheck ((NestedIG.literal.search (cert.length-1) good).isNone) "short budget succeeded"
        checked := checked+1
      for m in [0:2*n+4] do
        for j in [0,2*n-1,2*n,2*n+1] do
          let word := Nested.source n (List.replicate k m) j
          let valid := (k == 0 || m == 2*n) && j == 2*n
          requireCheck (NestedIG.literal.check cert word == valid) "nested checker"
          let some doc := PageIG.parse (String.mk word) | throw (IO.userError "nested document rejected")
          requireCheck (cleanHead (n+1) doc == valid) s!"nested observation {n}, {k}, {m}, {j}"
          total := total + 1
  IO.println s!"NestedIG | {total} comparisons of literal grammar with indexed tree query, {checked} search boundaries"

def main : IO UInt32 := do
  nestedChecks
  stackChecks
  boundaryChecks
  choiceChecks
  fenceChecks
  pageChoices
  let stdin ← IO.getStdin
  let mut total := 0
  let mut rejected := 0
  let mut different := 0
  let mut dslDiff := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let js ← IO.ofExcept (Json.parse line)
    let group ← IO.ofExcept (js.getObjValAs? String "group")
    let src ← IO.ofExcept (js.getObjValAs? String "src")
    total := total + 1
    let result := PageIG.parse src
    let expected := CM.parse src
    let syntaxTree := CM.Transducer.execute src
    if syntaxTree != CM.Surface.parse src || CM.Surface.interpret syntaxTree != expected then
      dslDiff := dslDiff + 1
      IO.println s!"DSL mismatch in {group}: {repr src}"
    if result != some expected then
      if result.isNone then rejected := rejected + 1 else different := different + 1
      IO.println (Json.mkObj [("group", .str group), ("src", .str src),
        ("expected", .str (reprStr expected)), ("actual", .str (reprStr result))]).compress
  requireCheck (total > 0) "no input cases (run scripts/indexed_checks.py)"
  IO.println s!"PageIG vs CM.parse | {total - rejected - different}/{total} ASTs equal, {rejected} rejected, {different} different"
  IO.println s!"DSL vs reference | {total - dslDiff}/{total} unresolved and resolved trees equal"
  return if rejected + different + dslDiff == 0 then 0 else 1
