import CM.Data
import CM.Ext.Lex

/-!
# CommonMark 0.31.2 lexical grammar

The source has normalized line endings. A lexical nonterminal sees a list
of Unicode scalar values and returns its synthesized attribute and the
remaining suffix. In this file `⋄` denotes concatenation and `/ₚ` ordered choice.
-/
namespace CM
namespace Lex

open PEG

local infixr:65 " ⋄ " => PEG.seq
local infixr:60 " /ₚ " => PEG.alt

def hspace := oneOf " \t"
def hspaces := star hspace
def gap := hspaces ⋄ opt (ch '\n' ⋄ hspaces)
def gap₁ := plus hspace ⋄ opt (ch '\n' ⋄ hspaces) /ₚ ch '\n' ⋄ hspaces
def endOfLine := hspaces ⋄ (ch '\n' /ₚ eof)
def escaped := ch '\\' ⋄ test "ASCII punctuation" asciiPunct
def letter := test "ASCII letter" Char.isAlpha
def alnum := test "ASCII alphanumeric" Char.isAlphanum
def visible := test "neither ASCII control nor space" (fun c => c.toNat > 32 && c.toNat != 127)

-- §6.6. Character references and escapes are *not* interpreted in raw HTML.
def tagName := letter ⋄ star (alnum /ₚ ch '-')
def attributeName := (letter /ₚ oneOf "_:") ⋄ star (alnum /ₚ oneOf "_.:-")

def quoted (c : Char) := ch c ⋄ star (except (ch c)) ⋄ ch c

def attributeValue :=
  quoted '\'' /ₚ quoted '"' /ₚ plus (except (oneOf " \t\n\"'=<>`"))

def htmlAttribute :=
  gap₁ ⋄ attributeName ⋄ opt (gap ⋄ ch '=' ⋄ gap ⋄ attributeValue)

def openTag := ch '<' ⋄ tagName ⋄ star htmlAttribute ⋄ gap ⋄ opt (ch '/') ⋄ ch '>'
def closeTag := lit "</" ⋄ tagName ⋄ gap ⋄ ch '>'
def through (stop : String) := star (except (lit stop)) ⋄ lit stop
def comment := lit "<!--" ⋄ (ch '>' /ₚ lit "->" /ₚ through "-->")
def processingInstruction := lit "<?" ⋄ through "?>"
def declaration := lit "<!" ⋄ letter ⋄ through ">"
def cdata := lit "<![CDATA[" ⋄ through "]]>"

def htmlAlternatives : List IG.LexArm := [
  ⟨"OpenTag", openTag⟩,
  ⟨"ClosingTag", closeTag⟩,
  ⟨"HTMLComment", comment⟩,
  ⟨"ProcessingInstruction", processingInstruction⟩,
  ⟨"Declaration", declaration⟩,
  ⟨"CDATA", cdata⟩
]

def htmlRules := IG.LexArm.rules htmlAlternatives
def htmlWinner := IG.LexArm.winner htmlAlternatives
def wholeTag := IG.Probe.peg ((openTag /ₚ closeTag) ⋄ eof)

-- §6.5. The scheme and DNS labels have independent length constraints.
def scheme := letter ⋄ plus (alnum /ₚ oneOf "+.-")
def uriBody := star (neg (oneOf "<>") ⋄ visible)
def emailLocal := plus (alnum /ₚ oneOf ".!#$%&'*+/=?^_`{|}~-")
def dnsLabel := alnum ⋄ star (alnum /ₚ ch '-')
def emailAddress := emailLocal ⋄ ch '@' ⋄ dnsLabel ⋄ star (ch '.' ⋄ dnsLabel)

def uri (cs : Chars) : Option (Target × String × Chars) := do
  let xs ← (ch '<').tail? cs
  let (n, rest) ← scheme.run xs
  guard (n ≤ 32)
  let (m, ys) ← (ch ':' ⋄ uriBody).run rest
  let zs ← (ch '>').tail? ys
  let body := String.mk (xs.take (n+m))
  return (⟨body, ""⟩, body, zs)

def email (cs : Chars) : Option (Target × String × Chars) := do
  let xs ← (ch '<').tail? cs
  let (addr, ys) ← emailAddress.capture xs
  let zs ← (ch '>').tail? ys
  let [_, domain] := addr.splitOn "@" | none
  guard ((domain.splitOn ".").all (fun s => s.length ≤ 63 && !s.endsWith "-"))
  return (⟨"mailto:" ++ addr, ""⟩, addr, zs)

-- §6.3. Label spelling retains escapes and character references.
def labelBody := star (escaped /ₚ except (oneOf "[]"))
def blankLine := ch '\n' ⋄ hspaces ⋄ ch '\n'

def delimited (l r : Char) (body : PEG) (cs : Chars) : Option (String × Chars) := do
  let xs ← (ch l).tail? cs
  let (raw, ys) ← body.capture xs
  let zs ← (ch r).tail? ys
  return (unescape raw, zs)

def titleForm (l r : Char) :=
  delimited l r (star (escaped /ₚ neg blankLine ⋄ except (ch l /ₚ ch r)))

def title := derive [
  rule "DoubleQuotedTitle" (titleForm '"' '"'),
  rule "SingleQuotedTitle" (titleForm '\'' '\''),
  rule "ParenthesizedTitle" (titleForm '(' ')')
]

def angled := delimited '<' '>' (star (escaped /ₚ except (oneOf "<>\n")))

/-- Counter grammar for bare destinations. The inherited depth counts only
unescaped parentheses. At depth zero a right parenthesis is lookahead for
the *surrounding* grammar. No fixed depth limit is needed. -/
def balanced : Chars → Nat → Nat → Bool → Option (Nat × Chars)
  | [], d, n, _ => if d == 0 then some (n, []) else none
  | c :: cs, d, n, slash =>
    if slash && asciiPunct c then balanced cs d (n+1) false
    else if c.toNat ≤ 32 || c.toNat == 127 || (c == ')' && d == 0) then
      if d == 0 then some (n, c :: cs) else none
    else if c == '(' then balanced cs (d+1) (n+1) false
    else if c == ')' then balanced cs (d-1) (n+1) false
    else balanced cs d (n+1) (c == '\\')

def bare (cs : Chars) : Option (String × Chars) := do
  guard (cs.head? != some '<')
  let (n, ys) ← balanced cs 0 0 false
  guard (n > 0)
  return (unescape (String.mk (cs.take n)), ys)

def destination := derive [
  rule "AngleDestination" angled,
  rule "BareDestination" bare
]

/-- The ending participates in the choice. A title on the following line
with trailing garbage does not invalidate a complete one-line definition. -/
def finish (ending : PEG) (url : String) : Chars → Option (Target × Chars) :=
  derive [
    rule "WithTitle" (fun cs => do
      let xs ← gap₁.tail? cs
      let (t, ys) ← title xs
      let zs ← ending.tail? ys
      return (⟨url, t⟩, zs)),
    rule "WithoutTitle" (fun cs => do
      let zs ← ending.tail? cs
      return (⟨url, ""⟩, zs))
  ]

def inlineEnd := gap ⋄ ch ')'
def inlineBody := derive [
  rule "EmptyTarget" (fun cs => do
    let zs ← (ch ')').tail? cs
    return (Target.mk "" "", zs)),
  rule "DestinationAndOptionalTitle" (fun cs => do
    let (url, ys) ← destination cs
    finish inlineEnd url ys)
]

def definitionStart := opt (ch ' ') ⋄ opt (ch ' ') ⋄ opt (ch ' ')

end Lex

def rawHtml (cs : Chars) : Option (String × Chars) := derive Lex.htmlRules cs

def completeTag (s : String) : Bool :=
  Lex.wholeTag.run s.toList

def autolink := derive [
  rule "URIAutolink" Lex.uri,
  rule "EmailAutolink" Lex.email
]

def inlineTarget (cs : Chars) : Option (Target × Chars) := do
  let xs ← (PEG.seq (.ch '(') Lex.gap).tail? cs
  Lex.inlineBody xs

/-- Collapse only spaces, tabs and line endings, after Unicode case folding. -/
def normalizeLabel (s : String) : String := Id.run do
  let mut pending := false
  let mut out := ""
  for c in (caseFold s).toList do
    if " \t\n\r".contains c then pending := !out.isEmpty
    else
      if pending then out := out.push ' '
      pending := false
      out := out.push c
  return out

def label (cs : Chars) : Option (String × Chars) := do
  let '[' :: xs := cs | none
  let (n, ']' :: ys) ← Lex.labelBody.run xs | none
  guard (n ≤ 999)
  let key := normalizeLabel (String.mk (xs.take n))
  guard (!key.isEmpty)
  return (key, ys)

/-- §4.7. A definition must begin a paragraph or directly follow another
definition. Its returned suffix starts at the next line, if one exists. -/
def refDef (cs : Chars) : Option (String × Target × Chars) := do
  let start ← Lex.definitionStart.tail? cs
  let (key, ':' :: xs) ← label start | none
  let ys ← Lex.gap.tail? xs
  let (url, zs) ← Lex.destination ys
  let (t, rest) ← Lex.finish Lex.endOfLine url zs
  return (key, t, rest)

end CM
