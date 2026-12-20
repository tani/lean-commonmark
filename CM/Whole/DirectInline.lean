import CM.Whole.DirectURL
import CM.Grammar

/-!
# Direct destinations retain independent payloads

Both links have display x. In each case the direct alternative succeeds
before reference lookup. The inherited environment is arbitrary and no
balance test is imposed on either parenthesis word.
-/
namespace CM.Whole.Direct
open InlineGrammar

private def before (env : Refs) (w z : Chars) (prev : Char) (n i : Nat) (xs : Stack) : State :=
  { refs := env, rest := '[' :: 'x' :: ']' :: (after w ++ z), prev,
    height := n, epoch := i, items := xs }

private def opened (env : Refs) (w z : Chars) (n i : Nat) (xs : Stack) : State :=
  { refs := env, rest := 'x' :: ']' :: (after w ++ z), prev := '[',
    height := n+1, epoch := i, items := .node (.text "[") :: xs,
    brackets := [⟨'[' :: 'x' :: ']' :: (after w ++ z),n,false,i⟩] }

private def filled (env : Refs) (w z : Chars) (n i : Nat) (xs : Stack) : State :=
  { refs := env, rest := ']' :: (after w ++ z), prev := 'x',
    height := n+2, epoch := i,
    items := .node (.text "x") :: .node (.text "[") :: xs,
    brackets := [⟨'[' :: 'x' :: ']' :: (after w ++ z),n,false,i⟩] }

private def closed (env : Refs) (w z : Chars) (n i : Nat) (xs : Stack) : State :=
  { refs := env, rest := z, prev := ')', height := n+1, epoch := i+1,
    items := .node (.link (target w) [.text "x"]) :: xs }

private theorem link_step (env : Refs) (w z raw : Chars)
    (h : inlineTarget (after w ++ z) = some (target w,z)) :
    derive linkRules ⟨env,raw,after w ++ z⟩ = some (target w,z,')') := by
  apply first_iff.mp
  refine .hit ?_
  simp only [rule,h,Option.bind_eq_bind,Option.bind]
  rfl

private theorem close_step (env : Refs) (w z : Chars)
    (h : inlineTarget (after w ++ z) = some (target w,z))
    (n i : Nat) (xs : Stack) :
    First productions (filled env w z n i xs) (closed env w z n i xs) := by
  unfold productions
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
    (.skip rfl (.skip rfl (.hit ?_))))))))
  simp only [rule,closeBracket,filled,beq_self_eq_true,bne_self_eq_false,Bool.and_false,
    Bool.false_eq_true,↓reduceIte,link_step env w z _ h,Nat.add_sub_cancel_left]
  rfl

private theorem link (env : Refs) (w z : Chars) (prev : Char)
    (h : inlineTarget (after w ++ z) = some (target w,z)) (n i : Nat) (xs : Stack)
    {t : State} (tail : Derives (closed env w z n i xs) t) :
    Derives (before env w z prev n i xs) t := by
  refine .step (t := opened env w z n i xs) (first_iff.mpr rfl) ?_
  refine .step (t := filled env w z n i xs) (first_iff.mpr rfl) ?_
  exact .step (close_step env w z h n i xs) tail

theorem inline_eq
    (env : Refs) (u v : Chars) (hu : Parens u) (hv : Parens v) :
    CM.inlines env (uses u v) =
      [.link (target u) [.text "x"], .link (target v) [.text "x"]] := by
  let a : Stack := [.node (.link (target u) [.text "x"])]
  let z := '[' :: 'x' :: ']' :: after v
  apply inlines_iff.mpr
  refine ⟨closed env v [] 1 1 a,?_,rfl⟩
  have split : (uses u v).toList = '[' :: 'x' :: ']' :: (after u ++ z) := by
    change (("[x]".toList ++ after u) ++ "[x]".toList) ++ after v = _
    simp only [List.append_assoc]
    rfl
  rw [split]
  refine link env u z '\n' (inlineTarget_eq u z hu) 0 0 [] ?_
  have second := link env v [] ')' (inlineTarget_eq v [] hv) 1 1 a
    (t := closed env v [] 1 1 a) (.done rfl)
  simpa only [before,closed,List.append_nil,z,a] using second

end CM.Whole.Direct
