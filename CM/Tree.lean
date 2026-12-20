import CM.Base

namespace CM

/-- The abstract syntax of resolved documents. Every inline leaf is parsed
    in the environment synthesized by the entire block forest. -/
inductive Tree where
  | para (children : List Inline)
  | heading (level : Nat) (children : List Inline)
  | thematic
  | code (info content : String)
  | raw (html : String)
  | quote (children : List Tree)
  | list (start : Option Nat) (tight : Bool) (items : List (List Tree))
  deriving Repr, BEq, Inhabited

abbrev Document := List Tree

/-- Inherited attribute at paragraph and heading leaves. -/
def resolveBlock (parse : String → List Inline) : Block → Tree
  | .para s => .para (parse s)
  | .heading n s => .heading n (parse s)
  | .thematic => .thematic
  | .code info content => .code info content
  | .raw html => .raw html
  | .quote bs => .quote (bs.map (resolveBlock parse))
  | .list n t items => .list n t (items.map (fun bs => bs.map (resolveBlock parse)))
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rename_i h₁ x h₂; have := List.sizeOf_lt_of_mem h₁; have := List.sizeOf_lt_of_mem h₂; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

/-- The boolean records whether a CR has just emitted LF. An immediately
following LF is suppressed. The accumulator holds the output in reverse. -/
def normalizeRev : Chars → Bool → Chars → Chars
  | [], _, acc => acc.reverse
  | c :: cs, wasCR, acc =>
    if wasCR && c == '\n' then normalizeRev cs false acc
    else
      let v := if c == '\x00' then '�' else if c == '\r' then '\n' else c
      normalizeRev cs (c == '\r') (v :: acc)

/-- Preprocessing at the interface to the line grammar (§2.1, §2.3). -/
def normalize (s : String) : String :=
  String.mk (normalizeRev s.toList false [])

end CM
