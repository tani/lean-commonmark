import Std
namespace CM

abbrev Chars := List Char
structure Target where
  url : String
  title : String := ""
  deriving Repr, Inhabited, BEq

abbrev Refs := Std.HashMap String Target

inductive Inline where
  | text (s : String)
  | code (s : String)
  | raw (s : String)
  | softBreak
  | hardBreak
  | emph (xs : List Inline)
  | strong (xs : List Inline)
  | link (dest : Target) (xs : List Inline)
  | image (dest : Target) (xs : List Inline)
  deriving Repr, Inhabited, BEq

inductive Block where
  | para (src : String)
  | heading (level : Nat) (src : String)
  | thematic
  | code (info content : String)
  | raw (html : String)
  | quote (children : List Block)
  | list (start : Option Nat) (tight : Bool) (items : List (List Block))
  deriving Repr, Inhabited, BEq

def asciiPunct (c : Char) : Bool :=
  ('!' ≤ c && c ≤ '/') || (':' ≤ c && c ≤ '@') ||
  ('[' ≤ c && c ≤ '`') || ('{' ≤ c && c ≤ '~')

structure Rule (ι ο : Type) where
  name : String
  match? : ι → Option ο

def rule {ι ο : Type} (name : String) (f : ι → Option ο) : Rule ι ο := ⟨name, f⟩

def derive {ι ο : Type} (rules : List (Rule ι ο)) (input : ι) : Option ο :=
  rules.findSome? (fun r => r.match? input)

end CM
