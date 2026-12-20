import CM.Tree

/-!
# A lossless finite-alphabet wire format for source and resolved syntax

The disjoint source and syntax alphabets let a letter projection recover
the original input, including CR, LF and NUL. Each document carries a
preorder serialization of the entire resolved tree. In particular a link
stores the actual URL and title at each occurrence, with no references to
external data. Strings have a field terminator distinct from any character.
Numbers use bijective binary, least significant digit first.
-/

namespace CM.Whole

inductive Tag where
  | doc | stop | bit0 | bit1 | absent | present | tight | loose
  | tree | treesEnd | item | itemsEnd | span | spansEnd
  | para | heading | thematic | code | raw | quote | list
  | text | monospace | inlineHtml | softBreak | hardBreak | emph | strong | link | image
  deriving DecidableEq, Repr

inductive Event where
  | tag (t : Tag)
  | glyph (c : Char)
  deriving DecidableEq, Repr

abbrev Sym := Char ⊕ Event
abbrev Tape := List Event
abbrev Word := List Sym
open Event

def string (s : String) : Tape := s.toList.map glyph ++ [tag .stop]

def number : Nat → Tape
  | 0 => [tag .stop]
  | n+1 => (if n % 2 = 0 then tag .bit0 else tag .bit1) :: number (n/2)
termination_by n => n
decreasing_by omega

def initial : Option Nat → Tape
  | none => [tag .absent]
  | some n => tag .present :: number n

def destination (d : Target) : Tape := string d.url ++ string d.title

mutual
  def leaf : Inline → Tape
    | .text s => tag .text :: string s
    | .code s => tag .monospace :: string s
    | .raw s => tag .inlineHtml :: string s
    | .softBreak => [tag .softBreak]
    | .hardBreak => [tag .hardBreak]
    | .emph xs => tag .emph :: spans xs
    | .strong xs => tag .strong :: spans xs
    | .link d xs => tag .link :: (destination d ++ spans xs)
    | .image d xs => tag .image :: (destination d ++ spans xs)

  def spans : List Inline → Tape
    | [] => [tag .spansEnd]
    | x :: xs => tag .span :: (leaf x ++ spans xs)
end

mutual
  def block : Tree → Tape
    | .para xs => tag .para :: spans xs
    | .heading n xs => tag .heading :: (number n ++ spans xs)
    | .thematic => [tag .thematic]
    | .code i s => tag .code :: (string i ++ string s)
    | .raw s => tag .raw :: string s
    | .quote children => tag .quote :: blocks children
    | .list start tight children =>
        tag .list :: ((if tight then tag .tight else tag .loose) ::
          (initial start ++ items children))

  def blocks : Document → Tape
    | [] => [tag .treesEnd]
    | x :: xs => tag .tree :: (block x ++ blocks xs)

  def items : List Document → Tape
    | [] => [tag .itemsEnd]
    | x :: xs => tag .item :: (blocks x ++ items xs)
end

def encode (xs : Chars) (d : Document) : Word :=
  xs.map Sum.inl ++ (tag .doc :: blocks d).map Sum.inr

def sourceLetter : Sym → Option Char
  | .inl c => some c
  | .inr _ => none

theorem project (xs : Chars) (d : Document) : (encode xs d).filterMap sourceLetter = xs := by
  have left (u : Chars) : (u.map Sum.inl).filterMap sourceLetter = u := by
    induction u <;> simp_all [sourceLetter]
  have right (t : Tape) : (t.map Sum.inr).filterMap sourceLetter = [] := by
    induction t <;> simp_all [sourceLetter]
  rw [encode,List.filterMap_append,left,right,List.append_nil]

end CM.Whole
