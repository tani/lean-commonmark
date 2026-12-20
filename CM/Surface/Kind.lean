import CM.Base

namespace CM.Surface

/-- Finite structural categories. Literal single emphasis markers remain
visible when the delimiter algorithm leaves them unmatched. -/
inductive Kind where
  | definition | para | heading | codeBlock | thematic | htmlBlock
  | quote | bulletList | orderedList | item
  | text | stray | code | raw | softBreak | hardBreak | emph | strong
  | link | reference | image | refImage
  deriving Repr, DecidableEq, Inhabited

def textKind (s : String) : Kind :=
  if s == "*" || s == "_" then .stray else .text

/-- Half-open offsets measured in Unicode scalar values. -/
structure Span where
  kind : Kind
  start : Nat
  stop : Nat
  deriving Repr, BEq, Inhabited

end CM.Surface
