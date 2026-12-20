import CM.Whole.Direct
import CM.Lex
import CM.PEGProof

/-! The angle-bracket branch of inline destinations accepts even
unbalanced strings of parentheses and leaves its suffix untouched. -/
namespace CM.Whole.Direct
open PEG

private def letter := alt Lex.escaped (except (oneOf "<>\n"))

private theorem consume (w z : Chars) (hw : Parens w) :
    (star letter).run (w ++ '>' :: z) = some (w.length,'>' :: z) := by
  induction w with
  | nil =>
    have stop : letter.run ('>' :: z) = none := by
      simp (config := {decide := true}) [letter,Lex.escaped,ch,oneOf,PEG.except,PEG.any,
        run,chain,String.contains,String.any,String.anyAux]
    rw [List.nil_append,star_unfold,stop]
    rfl
  | cons c w ih =>
    have h : Parens w := fun x hx => hw x (List.mem_cons_of_mem c hx)
    have yes (rest : Chars) : letter.run (c :: rest) = some (1,rest) := by
      rcases hw c (List.mem_cons_self ..) with rfl|rfl <;>
        simp (config := {decide := true}) [letter,Lex.escaped,ch,oneOf,PEG.except,PEG.any,
          run,chain,String.contains,String.any,String.anyAux]
    rw [List.cons_append,star_unfold,yes]
    change addCount 1 ((star letter).run (w ++ '>' :: z)) = _
    rw [ih h]
    simp [addCount,Nat.add_comm]

private theorem literal (w : Chars) (hw : Parens w) :
    unescape (String.mk ('p' :: w)) = String.mk ('p' :: w) := by
  apply unescape_literal
  · simp only [List.mem_cons]
    rintro (h|h)
    · contradiction
    · rcases hw _ h with h | h <;> contradiction
  · simp only [List.mem_cons]
    rintro (h|h)
    · contradiction
    · rcases hw _ h with h | h <;> contradiction

private theorem angle (w z : Chars) (hw : Parens w) :
    Lex.angled ('<' :: 'p' :: (w ++ '>' :: z)) = some (String.mk ('p' :: w),z) := by
  have body : (star letter).run ('p' :: (w ++ '>' :: z)) =
      some (w.length+1,'>' :: z) := by
    have first (xs : Chars) : letter.run ('p' :: xs) = some (1,xs) := by
      simp (config := {decide := true}) [letter,Lex.escaped,ch,oneOf,PEG.except,PEG.any,
        run,chain,String.contains,String.any,String.anyAux]
    rw [star_unfold,first]
    change addCount 1 ((star letter).run (w ++ '>' :: z)) = _
    rw [consume w z hw]
    simp [addCount,Nat.add_comm]
  change Lex.delimited '<' '>' (star letter) _ = _
  have left (ys : Chars) : (ch '<').tail? ('<' :: ys) = some ys := rfl
  have right (ys : Chars) : (ch '>').tail? ('>' :: ys) = some ys := rfl
  simp [Lex.delimited,left,right,capture,body,literal w hw]

theorem inlineTarget_eq (w z : Chars) (hw : Parens w) :
    inlineTarget (after w ++ z) = some (target w,z) := by
  have pre (xs : Chars) : (seq (ch '(') Lex.gap).tail? ('(' :: '<' :: xs) =
      some ('<' :: xs) := by
    simp (config := {decide := true}) [Lex.inlineEnd,Lex.gap₁,Lex.gap,Lex.hspace,Lex.hspaces,
      ch,oneOf,opt,plus,run,repeatWith,chain,tail?,String.contains,String.any,String.anyAux]
  have skip (xs : Chars) : (ch ')').tail? ('<' :: xs) = none := rfl
  have noTitle : Lex.gap₁.tail? (')' :: z) = none := by
    simp (config := {decide := true}) [Lex.inlineEnd,Lex.gap₁,Lex.gap,Lex.hspace,Lex.hspaces,
      ch,oneOf,opt,plus,run,repeatWith,chain,tail?,String.contains,String.any,String.anyAux]
  have final : Lex.inlineEnd.tail? (')' :: z) = some z := by
    simp (config := {decide := true}) [Lex.inlineEnd,Lex.gap₁,Lex.gap,Lex.hspace,Lex.hspaces,
      ch,oneOf,opt,plus,run,repeatWith,chain,tail?,String.contains,String.any,String.anyAux]
  change inlineTarget ('(' :: '<' :: 'p' :: ((w ++ ['>',')']) ++ z)) = _
  rw [List.append_assoc,List.cons_append,List.cons_append,List.nil_append]
  simp [inlineTarget,pre,Lex.inlineBody,skip,Lex.destination,derive,rule,List.findSome?_cons,
    angle w (')' :: z) hw, Lex.finish,noTitle,final,target]

end CM.Whole.Direct
