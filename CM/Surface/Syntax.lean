import CM.Whole.Deferred

/-!
# The document before target resolution

A reference occurrence keeps its normalized key, even when an inline
destination elsewhere denotes the same URL. A direct link, an image with
an explicit destination and an autolink never consult the definition table.
The syntax tree retains the complete ordered definition tape, including
shadowed definitions. Inline choice sees only a finite presence function.

This is abstract syntax. Local lexical decoding (escapes, entities,
code-span whitespace) is inherited from the scanner. No such decoded
payload need be emitted by an annotation that records only constructors.
-/
namespace CM.Surface
open Whole

inductive Destination where
  | direct (value : Target)
  | reference (key : String)
  deriving Repr, BEq, Inhabited

inductive Inline where
  | text (s : String)
  | code (s : String)
  | raw (s : String)
  | softBreak
  | hardBreak
  | emph (xs : List Inline)
  | strong (xs : List Inline)
  | link (dest : Destination) (xs : List Inline)
  | image (dest : Destination) (xs : List Inline)
  deriving Repr, BEq, Inhabited

inductive Tree where
  | para (children : List Inline)
  | heading (level : Nat) (children : List Inline)
  | thematic
  | code (info content : String)
  | raw (html : String)
  | quote (children : List Tree)
  | list (start : Option Nat) (tight : Bool) (items : List (List Tree))
  deriving Repr, BEq, Inhabited

structure Document where
  definitions : References.Tape
  trees : List Tree
  deriving Repr, BEq, Inhabited

/-- Lexical actions supply literal leaves, including explicit autolinks.
Only a bracket-closing action can introduce a reference key. -/
def literal : CM.Inline → Inline
  | .text s => .text s
  | .code s => .code s
  | .raw s => .raw s
  | .softBreak => .softBreak
  | .hardBreak => .hardBreak
  | .emph xs => .emph (xs.map literal)
  | .strong xs => .strong (xs.map literal)
  | .link t xs => .link (.direct t) (xs.map literal)
  | .image t xs => .image (.direct t) (xs.map literal)

def destination : Deferred.Gift → Destination
  | .literal t => .direct t
  | .key k => .reference k.val

namespace Pending
open InlineGrammar (Delim compatible pairRules)

inductive Item where
  | node (v : Inline)
  | run (d : Delim)

abbrev Stack := List Item

def liftItem : InlineGrammar.Item → Item
  | .node v => .node (literal v)
  | .run d => .run d

def yieldNode : Item → Inline
  | .node v => v
  | .run d => .text (String.mk (List.replicate d.left d.marker))

def nearest (close : Delim) (body : List Inline) : Stack →
    Option (Delim × List Inline × Stack)
  | [] => none
  | .run d :: tail =>
      if compatible d close then some (d, body, tail)
      else nearest close (yieldNode (.run d) :: body) tail
  | .node v :: tail => nearest close (v :: body) tail

/-- Delimiter pairing is a syntactic decision. Its tests and priorities
are the same ones used by the executable grammar. -/
def closeRun (s : Stack) (d : Delim) : Stack :=
  match nearest d [] s with
  | none => .run d :: s
  | some (op, body, rest) =>
    match derive pairRules (op, d) with
    | none => .run d :: s
    | some double =>
      let n := if double then 2 else 1
      let rest := if op.left > n then .run { op with left := op.left - n } :: rest else rest
      let rest := .node (if double then .strong body else .emph body) :: rest
      if d.left > n then closeRun rest { d with left := d.left - n }
      else rest
termination_by d.left
decreasing_by
  split <;> omega

def reduceItem (s : Stack) (t : Item) : Stack :=
  match t with
  | .run d => if d.closes then closeRun s d else t :: s
  | _ => t :: s

def resolve (items : Stack) : List Inline :=
  (items.reverse.foldl reduceItem []).foldl (fun out t => yieldNode t :: out) []

/-- Replay the command sequence without inspecting any reference value. -/
def execute : List Deferred.Action → Stack
  | [] => []
  | .push xs :: commands => xs.map liftItem ++ execute commands
  | .wrap img g count :: commands =>
    let items := execute commands
    let body := resolve (items.take (count-1))
    let dest := destination g
    let v := if img then Inline.image dest body else Inline.link dest body
    .node v :: items.drop count

end Pending

def inlines (m : Deferred.Presence) (s : String) : List Inline :=
  Pending.resolve (Pending.execute (Deferred.plan m s).1.commands)

def tree (m : Deferred.Presence) : Block → Tree
  | .para s => .para (inlines m s)
  | .heading n s => .heading n (inlines m s)
  | .thematic => .thematic
  | .code info content => .code info content
  | .raw html => .raw html
  | .quote bs => .quote (bs.map (tree m))
  | .list n t items => .list n t (items.map (fun bs => bs.map (tree m)))
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rename_i h₁ x h₂; have := List.sizeOf_lt_of_mem h₁; have := List.sizeOf_lt_of_mem h₂; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

/-- Store keys alone. First-definition precedence concerns interpretation
and cannot change the choice of a link production. -/
def keySet (acc : Std.HashSet String) (w : References.Tape) : Std.HashSet String :=
  w.foldl (fun a b => a.insert b.1.val) acc

def presence (w : References.Tape) : Deferred.Presence :=
  let keys := keySet {} w
  fun k => if keys.contains k.val then some () else none

def build (bs : List Block) (w : References.Tape) : Document :=
  ⟨w,bs.map (tree (presence w))⟩

def parse (s : String) : Document :=
  let (bs,w) := References.extract (normalize s)
  build bs w

end CM.Surface
