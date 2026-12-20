import CM.Surface.Kind
import CM.Surface.Syntax

/-!
# Inline source positions

Positions refer to Unicode scalars in the logical paragraph or heading,
after block processing. They are independent of the lengths of decoded
entities, escaped text, normalized code, reference targets and titles.
The existing scanner supplies the actions. Only their origins and the
nesting of the resulting constituents are tracked here.
-/
namespace CM.Surface
open Whole

namespace Positioned
open InlineGrammar (Delim compatible pairRules)

private inductive Node where
  | branch (span : Span) (children : List Node)

private def Node.emit : Node → List Span → List Span
  | .branch span children, tail => span :: children.foldr Node.emit tail

private inductive Item where
  | node (v : Node)
  | run (atChar : Nat) (d : Delim)

private abbrev Stack := List Item

private def Item.start : Item → Nat
  | .node (.branch s _) => s.start
  | .run i _ => i

/-- A surviving single unit of a run is a stray marker. -/
private def yieldNode : Item → Node
  | .node v => v
  | .run i d => .branch ⟨if d.left == 1 then .stray else .text, i, i+d.left⟩ []

private def nearest (close : Delim) (body : List Node) : Stack →
    Option (Nat × Delim × List Node × Stack)
  | [] => none
  | .run i d :: tail =>
      if compatible d close then some (i,d,body,tail)
      else nearest close (yieldNode (.run i d) :: body) tail
  | .node v :: tail => nearest close (v :: body) tail

/-- Pair the rightmost units of the opener with the leftmost units of
the closer. The residual opener keeps its origin, the closer advances.
Both retain their initial widths for the modulo-three test. -/
private def closeRun (s : Stack) (j : Nat) (d : Delim) : Stack :=
  match nearest d [] s with
  | none => .run j d :: s
  | some (i,op,body,rest) =>
    match derive pairRules (op,d) with
    | none => .run j d :: s
    | some double =>
      let n := if double then 2 else 1
      let kind := if double then Kind.strong else Kind.emph
      let span := Span.mk kind (i + op.left - n) (j + n)
      let rest := if op.left > n then .run i {op with left := op.left - n} :: rest else rest
      let rest := .node (.branch span body) :: rest
      if d.left > n then closeRun rest (j+n) {d with left := d.left - n}
      else rest
termination_by d.left
decreasing_by split <;> omega

private def reduce (s : Stack) (t : Item) : Stack :=
  match t with
  | .run i d => if d.closes then closeRun s i d else t :: s
  | _ => t :: s

private def resolve (xs : Stack) : List Node :=
  (xs.reverse.foldl reduce []).foldl (fun out t => yieldNode t :: out) []

private def leaf (i j : Nat) (kind : Kind) : Node := .branch ⟨kind,i,j⟩ []

/-- Only autolinks are emitted as links by a single lexical action.
Their label omits the left and right angle brackets. -/
private def lexical (i j : Nat) : CM.Inline → Node
  | .text s => leaf i j (textKind s)
  | .code _ => leaf i j .code
  | .raw _ => leaf i j .raw
  | .softBreak => leaf i j .softBreak
  | .hardBreak => leaf i j .hardBreak
  | .link _ [.text s] => .branch ⟨.link,i,j⟩ [leaf (i+1) (j-1) (textKind s)]
  | .link _ _ => leaf i j .link
  | .image _ _ => leaf i j .image
  | .emph _ => leaf i j .emph
  | .strong _ => leaf i j .strong

private def locate (i j : Nat) : InlineGrammar.Item → Item
  | .node v => .node (lexical i j v)
  | .run d => .run i d

private def wrapKind : Bool → Deferred.Gift → Kind
  | false, .literal _ => .link
  | false, .key _ => .reference
  | true, .literal _ => .image
  | true, .key _ => .refImage

private def advance (i j : Nat) (xs : Stack) : Deferred.Action → Stack
  | .push items => items.map (locate i j) ++ xs
  | .wrap image gift count =>
    let (scope,rest) := xs.splitAt (count-1)
    match rest with
    | [] => xs
    | opener :: older =>
      let span := Span.mk (wrapKind image gift) opener.start j
      .node (.branch span (resolve scope)) :: older

/-- Fast path for common unescaped spellings. None of these guesses
determines the actual offset without a suffix-length check. -/
private def estimate : Deferred.Action → Nat
  | .push [.run d] => d.width
  | .push [.node (.text s)] | .push [.node (.raw s)] => s.length
  | .push [.node (.code s)] | .push [.node (.link _ [.text s])] => s.length + 2
  | .wrap _ (.literal t) _ => t.url.length + 3
  | _ => 1

/-- The remaining list is a suffix of the preceding one. Their length
difference gives the width, including any invisible source characters.
Check the proposed suffix by physical sharing when available. The
fallback has the same meaning on freshly allocated lists. -/
private def nextOffset (total i : Nat) (before after : Chars) (a : Deferred.Action) : Nat :=
  let j := min total (i + estimate a)
  let tail := before.drop (j-i)
  if withPtrEq tail after (fun _ => tail.length == after.length)
      (fun e => by simp [e]) then j
  else total - after.length

/-- A wrong estimate can cost a suffix traversal but never change
a position. The invariant is the scalar count at the current cursor. -/
private theorem nextOffset_eq (total i : Nat) (before after : Chars) (a : Deferred.Action)
    (cursor : i + before.length = total) :
    nextOffset total i before after a = total - after.length := by
  simp only [nextOffset,withPtrEq,List.length_drop,beq_iff_eq]
  split
  · omega
  · rfl

/-- Each transition emits one command. Consume it immediately, retaining
only pending brackets and source regions. -/
private def scan (m : Deferred.Presence) (total : Nat) :
    Nat → Nat → Deferred.Plan → Stack → Stack
  | 0, _, _, xs => xs
  | fuel+1, i, s, xs =>
    match Deferred.step m s with
    | none => xs
    | some t =>
      match t.commands with
      | [] => xs
      | a :: _ =>
        let j := nextOffset total i s.rest t.rest a
        scan m total fuel j {t with commands := []} (advance i j xs a)

def spans (m : Deferred.Presence) (s : String) : List Span :=
  let xs := scan m s.length s.length 0 {rest := s.toList} []
  (resolve xs).foldr Node.emit []

end Positioned

def inlineSpans (m : Deferred.Presence) (s : String) : List Span :=
  Positioned.spans m s

end CM.Surface
