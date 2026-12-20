import CM.Whole.Dyck
import CM.BlockProof
import CM.Destination

/-!
# A full lexical reduction with both success and failure

An unmatched right parenthesis *ends* a bare destination. In this slice
the remaining right parenthesis prevents the definition from ending. An
unclosed left parenthesis instead makes the scanner itself fail.
-/
namespace CM.Whole

private theorem case_x : caseFold "x" = "x" := by
  unfold caseFold String.foldl
  rw [String.foldlAux]
  simp (config := {decide := true}) [String.endPos]
  rw [String.foldlAux]
  simp (config := {decide := true}) [String.endPos]
theorem normalize_x : normalizeLabel "x" = "x" := by
  simp (config := {decide := true}) [normalizeLabel, case_x, String.contains, String.any, String.anyAux]


private theorem label_body_x (w : Chars) :
    Lex.labelBody.run ('x'::']'::':'::' '::'p'::w) = some (1,']'::':'::' '::'p'::w) := by
  simp (config := {decide := true}) [Lex.labelBody,Lex.escaped,PEG.ch,PEG.oneOf,PEG.except,PEG.any,
    PEG.run,PEG.repeatWith,PEG.chain,String.contains,String.any,String.anyAux]

private theorem consume_gap (w : Chars) :
    Lex.gap.tail? (' '::'p'::w) = some ('p'::w) := by
  simp (config := {decide := true}) [Lex.gap,Lex.hspace,Lex.hspaces,PEG.ch,PEG.oneOf,PEG.opt,
    PEG.run,PEG.repeatWith,PEG.chain,PEG.tail?,String.contains,String.any,String.anyAux]

private theorem bare_destination (w : Chars) :
    Lex.destination ('p'::w) = Lex.bare ('p'::w) := by
  cases h : Lex.bare ('p'::w) <;>
    simp [Lex.destination,derive,rule,List.findSome?_cons,show Lex.angled ('p'::w) = none by rfl,h]

private theorem no_title_gap (w : Chars) : Lex.gap₁.tail? (')'::w) = none := by
  simp (config := {decide := true}) [Lex.gap₁,Lex.hspace,Lex.hspaces,PEG.ch,PEG.oneOf,PEG.opt,
    PEG.plus,PEG.run,PEG.repeatWith,PEG.chain,PEG.tail?,String.contains,String.any,String.anyAux]

private theorem no_end (w : Chars) : Lex.endOfLine.tail? (')'::w) = none := by
  simp (config := {decide := true}) [Lex.endOfLine,Lex.hspace,Lex.hspaces,PEG.ch,PEG.oneOf,PEG.opt,
    PEG.eof,PEG.any,PEG.run,PEG.repeatWith,PEG.chain,PEG.tail?,String.contains,String.any,String.anyAux]

private theorem label_x (w : Chars) : label (definition w) = some ("x",':'::' '::'p'::w) := by
  change label ('['::'x'::']'::':'::' '::'p'::w) = _
  unfold label
  simp only [label_body_x]
  simp [guard, normalize_x]
  rfl

private theorem scan (w : Chars) (hw : Parens w) (d i : Nat) :
    if balancedAt w d then Lex.balanced w d i false = some (i + w.length,[])
    else Lex.balanced w d i false = none ∨
      ∃ k z, Lex.balanced w d i false = some (k,')' :: z) := by
  induction w generalizing d i with
  | nil => cases d <;> simp [balancedAt,Lex.balanced]
  | cons c w ih =>
    have h : Parens w := fun x hx => hw x (List.mem_cons_of_mem c hx)
    rcases hw c (List.mem_cons_self ..) with rfl | rfl
    · rw [balancedAt,List.length_cons,← Nat.add_assoc,Nat.add_right_comm i w.length]
      exact ih h (d+1) (i+1)
    · cases d with
      | zero =>
        change Lex.balanced _ _ _ _ = none ∨ ∃ k z, Lex.balanced (')' :: w) 0 i false = some (k,')' :: z)
        exact Or.inr ⟨i,w,rfl⟩
      | succ d =>
        rw [balancedAt,Lex.balanced,List.length_cons,← Nat.add_assoc,Nat.add_right_comm i w.length]
        exact ih h d (i+1)

private theorem no_finish (url : String) (w : Chars) :
    Lex.finish Lex.endOfLine url (')' :: w) = none := by
  simp [Lex.finish,derive,rule,List.findSome?_cons,no_title_gap,no_end]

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

theorem refDef_eq (w : Chars) (hw : Parens w) :
    refDef (definition w) = if Dyck w then some ("x",target w,[]) else none := by
  have start : PEG.tail? Lex.definitionStart (definition w) = some (definition w) := rfl
  have probe : Lex.balanced ('p' :: w) 0 0 false = Lex.balanced w 0 1 false := rfl
  have h := scan w hw 0 1
  simp only [refDef,start,Option.bind_eq_bind,Option.some_bind,label_x,consume_gap,
    bare_destination,Lex.bare,probe]
  split at h
  · rename_i hb
    rw [if_pos (show Dyck w from hb),h]
    have ht : ('p' :: w).take (1 + w.length) = 'p' :: w := by
      rw [Nat.add_comm, ← List.length_cons (a := 'p'), List.take_length]
    simp [guard,ht,literal w hw,Nat.add_comm]
    rfl
  · rename_i hb
    rw [if_neg (show ¬Dyck w from hb)]
    rcases h with h | ⟨k,z,h⟩
    · rw [h]; rfl
    · rw [h]
      by_cases hk : 0 < k <;> simp [guard,hk,no_finish,show (failure : Option Unit) = none by rfl]

theorem consumeDefs_eq (w : Chars) (hw : Parens w) (refs : Refs) :
    BlockGrammar.consumeDefs refs (definition w) =
    if Dyck w then (refs.insertIfNew "x" (target w),[]) else (refs,definition w) := by
  have eq := refDef_eq w hw
  by_cases h : Dyck w
  · rw [if_pos h] at eq ⊢
    rw [BlockGrammar.consumeDefs_some refs eq]
    exact BlockGrammar.consumeDefs_none _ rfl
  · rw [if_neg h] at eq ⊢
    exact BlockGrammar.consumeDefs_none _ eq

end CM.Whole
