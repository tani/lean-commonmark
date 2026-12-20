import CM.Tree

/-! HTML serialization. The grammar itself produces trees, independent of
    the choice of renderer. Raw HTML is emitted literally as in spec.json. -/
namespace CM.Html

def escape (s : String) : String :=
  s.foldl (fun out c => match c with
    | '&' => out ++ "&amp;"
    | '<' => out ++ "&lt;"
    | '>' => out ++ "&gt;"
    | '"' => out ++ "&quot;"
    | _ => out.push c) ""

private def hex (n : Nat) : Char :=
  Char.ofNat (if n < 10 then n + 48 else n + 55)

def uri (s : String) : String := Id.run do
  let mut out := ""
  for b in s.toUTF8 do
    let n := b.toNat
    let c := Char.ofNat n
    if c.isAlphanum || "-_.!~*'();,/?:@&=+$#%".contains c then
      out := out.push c
    else out := ((out.push '%').push (hex (n/16))).push (hex (n%16))
  return escape out

def titleAttr (s : String) : String :=
  if s.isEmpty then "" else " title=\"" ++ escape s ++ "\""

def inlineNode (alt : Bool) : Inline → String
  | .text s => escape s
  | .raw s => if alt then escape s else s
  | .code s => if alt then escape s else "<code>" ++ escape s ++ "</code>"
  | .softBreak => "\n"
  | .hardBreak => if alt then "\n" else "<br />\n"
  | .emph xs =>
    let body := String.join (xs.map (inlineNode alt))
    if alt then body else "<em>" ++ body ++ "</em>"
  | .strong xs =>
    let body := String.join (xs.map (inlineNode alt))
    if alt then body else "<strong>" ++ body ++ "</strong>"
  | .link d xs =>
    let body := String.join (xs.map (inlineNode alt))
    if alt then body else
      "<a href=\"" ++ uri d.url ++ "\"" ++ titleAttr d.title ++ ">" ++ body ++ "</a>"
  | .image d xs =>
    let body := String.join (xs.map (inlineNode true))
    if alt then body else
      "<img src=\"" ++ uri d.url ++ "\" alt=\"" ++ body ++ "\"" ++ titleAttr d.title ++ " />"

def spanHtml (xs : List Inline) := String.join (xs.map (inlineNode false))

def item (tight : Bool) (bs : List Tree) (body : String) : String :=
  let paragraph := fun t => match t with | Tree.para _ => tight | _ => false
  let pre := if bs.isEmpty || bs.head?.any paragraph then "" else "\n"
  let post := if bs.getLast?.any paragraph then body.dropRight 1 else body
  "<li>" ++ pre ++ post ++ "</li>\n"

def blockNode (tight : Bool) : Tree → String
  | .para xs =>
    if tight then spanHtml xs ++ "\n" else "<p>" ++ spanHtml xs ++ "</p>\n"
  | .heading n xs =>
    let tag := "h" ++ toString n
    "<" ++ tag ++ ">" ++ spanHtml xs ++ "</" ++ tag ++ ">\n"
  | .thematic => "<hr />\n"
  | .code info content =>
    let lang := String.mk (info.toList.takeWhile (fun c => !c.isWhitespace))
    let cls := if lang.startsWith "language-" then lang else "language-" ++ lang
    let attr := if lang.isEmpty then "" else " class=\"" ++ escape cls ++ "\""
    "<pre><code" ++ attr ++ ">" ++ escape content ++ "</code></pre>\n"
  | .raw html => html
  | .quote bs =>
    "<blockquote>\n" ++ String.join (bs.map (blockNode false)) ++ "</blockquote>\n"
  | .list n t items =>
    let tag := if n.isSome then "ol" else "ul"
    let attr := match n with
      | some start => if start != 1 then " start=\"" ++ toString start ++ "\"" else ""
      | none => ""
    let children := items.map (fun bs =>
      item t bs (String.join (bs.map (blockNode t))))
    "<" ++ tag ++ attr ++ ">\n" ++ String.join children ++ "</" ++ tag ++ ">\n"
termination_by tr => sizeOf tr
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rename_i h₁ x h₂; have := List.sizeOf_lt_of_mem h₁; have := List.sizeOf_lt_of_mem h₂; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

def render (doc : Document) := String.join (doc.map (blockNode false))

end CM.Html
