import CM.Whole.DyckDef
import CM.Whole.Direct
import CM.Grammar
import CM.FenceInput

/-!
# One definition followed by shortcut references or explicit links

The first line is consumed exactly when the parenthesis word in its
destination is balanced. A blank line separates it from a paragraph
starting with a label followed by a non-colon character.
In the negative case the source necessarily gives two paragraphs. The block
argument is shared by the three shortcuts and the two explicit links.
-/
namespace CM.Whole.Triplicate
open BlockGrammar

def source (w : Chars) : String := String.mk (definition w ++ "\n\n[x] [x] [x]".toList)

def doc (w : Chars) : Document :=
  [.para [.link (target w) [.text "x"], .text " ",
          .link (target w) [.text "x"], .text " ",
          .link (target w) [.text "x"]]]

private abbrev bytes := String.utf8ByteSize.go

private theorem extract_all (cs : Chars) (i : Nat) :
    String.extract.go₂ cs ⟨i⟩ ⟨i + bytes cs⟩ = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have pos := Char.utf8Size_pos c
    have ne : (⟨i⟩ : String.Pos) ≠ ⟨i + bytes (c :: cs)⟩ := by
      simp only [ne_eq,bytes,String.utf8ByteSize.go,String.Pos.mk.injEq]
      omega
    rw [String.extract.go₂,if_neg ne]
    have e : i + bytes (c :: cs) = i + c.utf8Size + bytes cs := by
      simp only [bytes,String.utf8ByteSize.go]; omega
    rw [e]
    exact congrArg (c :: ·) (ih _)

private theorem extract_string (c : Char) (cs : Chars) :
    (String.mk (c :: cs)).extract 0 (String.mk (c :: cs)).endPos = String.mk (c :: cs) := by
  have pos : 0 < bytes (c :: cs) := by
    rw [bytes,String.utf8ByteSize.go]
    have := Char.utf8Size_pos c
    omega
  have ne : ¬ (0 : String.Pos).byteIdx ≥ (String.mk (c :: cs)).endPos.byteIdx :=
    Nat.not_le.mpr pos
  rw [String.extract,if_neg ne,String.extract.go₁,if_pos rfl]
  have h := extract_all (c :: cs) 0
  rw [Nat.zero_add] at h
  exact congrArg String.mk h

private theorem prev_get_aux (cs : Chars) (z : Char) (i : Nat) :
    ∃ j : Nat, i ≤ j ∧
      String.utf8PrevAux (cs ++ [z]) ⟨i⟩ ⟨i + bytes (cs ++ [z])⟩ = ⟨j⟩ ∧
      String.utf8GetAux (cs ++ [z]) ⟨i⟩ ⟨j⟩ = z := by
  induction cs generalizing i with
  | nil =>
    refine ⟨i,Nat.le_refl _,?_,?_⟩
    · change String.utf8PrevAux [z] ⟨i⟩ ⟨i + (0 + z.utf8Size)⟩ = _
      rw [Nat.zero_add,String.utf8PrevAux]
      split
      · rfl
      · rename_i h; exact False.elim (h rfl)
    · rw [List.nil_append,String.utf8GetAux,if_pos rfl]
  | cons c cs ih =>
    obtain ⟨j,hj,hp,hg⟩ := ih (i+c.utf8Size)
    have pos := Char.utf8Size_pos c
    have nonempty : 0 < bytes (cs ++ [z]) := by
      cases cs <;> simp only [bytes,List.nil_append,List.cons_append,String.utf8ByteSize.go]
      · have := Char.utf8Size_pos z; omega
      · rename_i a _; have := Char.utf8Size_pos a; omega
    refine ⟨j,by omega,?_,?_⟩
    · have e : i + bytes (c :: cs ++ [z]) = i + c.utf8Size + bytes (cs ++ [z]) := by
        simp only [bytes,List.cons_append,String.utf8ByteSize.go]; omega
      rw [e,List.cons_append,String.utf8PrevAux,if_neg]
      · exact hp
      · change (⟨i+c.utf8Size⟩ : String.Pos) ≠ _
        simp only [ne_eq,String.Pos.mk.injEq]; omega
    · rw [List.cons_append,String.utf8GetAux,if_neg]
      · exact hg
      · simp only [ne_eq,String.Pos.mk.injEq]; omega

private theorem prev_get (cs : Chars) (z : Char) :
    let s := String.mk (cs ++ [z])
    s.get (s.prev s.endPos) = z := by
  dsimp only
  obtain ⟨j,_,hp,hg⟩ := prev_get_aux cs z 0
  rw [Nat.zero_add] at hp
  have ne : (String.mk (cs ++ [z])).endPos ≠ 0 := by
    change (⟨bytes (cs ++ [z])⟩ : String.Pos) ≠ ⟨0⟩
    simp only [ne_eq,String.Pos.mk.injEq]
    cases cs <;> simp only [bytes,List.nil_append,List.cons_append,String.utf8ByteSize.go]
    · have := Char.utf8Size_pos z; omega
    · rename_i c _; have := Char.utf8Size_pos c; omega
  rw [String.prev,if_neg ne,String.get]
  change String.utf8GetAux _ ⟨0⟩ (String.utf8PrevAux _ ⟨0⟩ ⟨bytes (cs ++ [z])⟩) = z
  rw [hp]; exact hg

private theorem left (cs : Chars) :
    Substring.takeWhileAux (String.mk ('[' :: cs)) (String.mk ('[' :: cs)).endPos
      Char.isWhitespace 0 = 0 := by
  rw [Substring.takeWhileAux]
  split
  · rw [if_neg (by exact Bool.false_ne_true)]
  · rfl

private theorem trimLeft (w : Chars) :
    (String.mk (definition w)).trimLeft = String.mk (definition w) := by
  change (String.mk ('[' :: ('x' :: ']' :: ':' :: ' ' :: 'p' :: w))).trimLeft = _
  let cs := 'x' :: ']' :: ':' :: ' ' :: 'p' :: w
  let s := String.mk ('[' :: cs)
  change s.extract (Substring.takeWhileAux s s.endPos Char.isWhitespace 0) s.endPos = s
  rw [left cs,extract_string]

private theorem trim (w : Chars) (hw : Parens w) :
    (String.mk (definition w)).trim = String.mk (definition w) := by
  let cs := 'x' :: ']' :: ':' :: ' ' :: 'p' :: w
  let s := String.mk ('[' :: cs)
  have e : ∃ xs z, s = String.mk (xs ++ [z]) ∧ z.isWhitespace = false := by
    change ∃ xs z, String.mk (definition w) = String.mk (xs ++ [z]) ∧ _
    cases List.eq_nil_or_concat w with
    | inl h => subst w; exact ⟨"[x]: ".toList,'p',rfl,by decide⟩
    | inr h =>
      obtain ⟨v,z,hz⟩ := h
      have hz' := hw z (by rw [hz]; simp [List.concat_eq_append])
      refine ⟨definition v,z,?_,?_⟩
      · rw [hz,List.concat_eq_append,definition,definition,List.append_assoc]
      · rcases hz' with rfl | rfl <;> decide
  have endClean : (s.get (s.prev s.endPos)).isWhitespace = false := by
    obtain ⟨xs,z,h,hz⟩ := e
    rw [h,prev_get]; exact hz
  have right : Substring.takeRightWhileAux s 0 Char.isWhitespace s.endPos = s.endPos := by
    rw [Substring.takeRightWhileAux]
    split
    · simp only [endClean,Bool.not_false,↓reduceIte]
    · rfl
  let i := Substring.takeWhileAux s s.endPos Char.isWhitespace 0
  change s.extract i (Substring.takeRightWhileAux s i Char.isWhitespace s.endPos) = s
  have zero : i = 0 := left cs
  rw [zero,right]
  exact extract_string _ _


private def refs (w : Chars) : Refs := ({} : Refs).insertIfNew "x" (target w)
private def uses := "[x] [x] [x]"
private def footer (r : Chars) := String.mk ('[' :: 'x' :: ']' :: r)
private def lines (w r : Chars) : Source := #[definition w,[],(footer r).toList]
private def whole (w r : Chars) := String.mk (definition w ++ '\n' :: '\n' :: (footer r).toList)

private structure Valid (r : Chars) : Prop where
  clean : ∀ c ∈ r, c ≠ '\r' ∧ c ≠ '\x00' ∧ c ≠ '\n'
  start : r.head? ≠ some ':'
  stop : ∃ xs z, r = xs ++ [z] ∧ z.isWhitespace = false

private theorem normalized (w r : Chars) (hw : Parens w) (hr : Valid r) :
    normalize (whole w r) = whole w r := by
  apply normalize_clean
  intro c h
  change c ∈ definition w ++ (['\n','\n','[','x',']'] ++ r) at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · have all : ∀ a ∈ "[x]: p".toList, a ≠ '\r' ∧ a ≠ '\x00' := by decide
      exact all c h
    · rcases hw c h with rfl|rfl <;> decide
  · rcases List.mem_append.mp h with h|h
    · have all : ∀ a ∈ ['\n','\n','[','x',']'], a ≠ '\r' ∧ a ≠ '\x00' := by decide
      exact all c h
    · exact ⟨(hr.clean c h).1,(hr.clean c h).2.1⟩

private theorem split_lf (u v line : Chars) (acc : Source) (h : '\n' ∉ u) :
    splitLines (u ++ '\n' :: v) line acc =
      splitLines v [] (acc.push (line.reverse ++ u)) := by
  induction u generalizing line with
  | nil => simp [splitLines]
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitLines, Ne.symm h.1, ih _ h.2]

private theorem final_line (r line : Chars) (acc : Source)
    (hn : line ≠ []) (clean : '\n' ∉ r) :
    splitLines r line acc = acc.push (line.reverse ++ r) := by
  induction r generalizing line with
  | nil => cases line <;> simp_all [splitLines]
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at clean
    simp [splitLines, Ne.symm clean.1, ih (c :: line) (by simp) clean.2]

private theorem line_input (w r : Chars) (hw : Parens w) (hr : Valid r) :
    splitSource (whole w r) = lines w r := by
  have off : '\n' ∉ definition w := by
    intro h
    rcases List.mem_append.mp h with h|h
    · exact (by decide : '\n' ∉ "[x]: p".toList) h
    · rcases hw '\n' h with h|h <;> contradiction
  change splitLines (definition w ++ '\n' :: '\n' :: (footer r).toList) [] #[] = _
  rw [split_lf _ _ _ _ off]
  change splitLines r [']','x','['] #[definition w,[]] = _
  have clean : '\n' ∉ r := fun h => (hr.clean _ h).2.2 rfl
  rw [final_line _ _ _ (by simp) clean]
  rfl

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

private theorem op1 (tail : Chars) : opening ⟨⟨'[' :: tail,0⟩,none⟩ false = .text := by
  let v : View := ⟨⟨'[' :: tail,0⟩,none⟩
  change (derive openingRules ⟨v,'[' :: tail,0,false⟩).getD .text = _
  apply Eq.trans (b := (some Opening.text).getD .text) _ rfl
  apply congrArg (fun x : Option Opening => x.getD .text)
  apply first_iff.mp
  unfold openingRules
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
    (.skip rfl (.skip ?_ (.skip ?_ (.hit rfl)))))))))
  · have h : "-_*".contains '[' = false := by simp (config := {decide := true}) [String.contains,String.any,String.anyAux]
    simp [rule,h,guard]
  · have m : marker v.line = none := by
      have hy : "-+*".contains '[' = false := by simp (config := {decide := true}) [String.contains,String.any,String.anyAux]
      have d : ((('[' :: tail).take 10).takeWhile Char.isDigit) = [] := by rfl
      simp only [marker,derive,markerRules,rule,List.findSome?_cons,
        show (v.line.strip 3).chars = '[' :: tail from rfl,List.head?_cons,
        Option.bind_eq_bind,Option.bind,hy,d]
      rfl
    simp [rule,m,guard]
private theorem op0 : opening ⟨⟨[],0⟩,none⟩ true = .blank := by rfl

private theorem trimUses (r : Chars) (hr : Valid r) :
    (footer r).trimLeft = (footer r) ∧ (footer r).trim = (footer r) := by
  let cs := 'x' :: ']' :: r
  have l : Substring.takeWhileAux (footer r) (footer r).endPos Char.isWhitespace 0 = 0 := left cs
  have endClean : ((footer r).get ((footer r).prev (footer r).endPos)).isWhitespace = false := by
    obtain ⟨xs,z,eq,hz⟩ := hr.stop
    have e : footer r = String.mk (('[' :: 'x' :: ']' :: xs) ++ [z]) := by rw [eq]; rfl
    rw [e,prev_get]; exact hz
  have right : Substring.takeRightWhileAux (footer r) 0 Char.isWhitespace (footer r).endPos = (footer r).endPos := by
    rw [Substring.takeRightWhileAux]
    split
    · simp only [endClean,Bool.not_false,↓reduceIte]
    · rfl
  let i := Substring.takeWhileAux (footer r) (footer r).endPos Char.isWhitespace 0
  change (footer r).extract i (footer r).endPos = (footer r) ∧
    (footer r).extract i (Substring.takeRightWhileAux (footer r) i Char.isWhitespace (footer r).endPos) = (footer r)
  rw [show i = 0 from l,right]
  exact ⟨extract_string '[' cs,extract_string '[' cs⟩

private theorem useLabel (t : Chars) :
    label ('[' :: 'x' :: ']' :: t) = some ("x",t) := by
  have h : Lex.labelBody.run ('x'::']'::t) = some (1,']'::t) := by
    simp (config := {decide := true}) [Lex.labelBody,Lex.escaped,PEG.ch,PEG.oneOf,PEG.except,PEG.any,
      PEG.run,PEG.repeatWith,PEG.chain,String.contains,String.any,String.anyAux]
  unfold label
  simp only [h]
  simp [guard, normalize_x]
  rfl

private theorem notDef (r : Chars) (hr : Valid r) : refDef (footer r).toList = none := by
  let cs := '[' :: 'x' :: ']' :: r
  have first : Lex.definitionStart.tail? (footer r).toList = some cs := by rfl
  rw [refDef,first]
  have h : label cs = some ("x",r) := useLabel _
  simp only [Option.bind_eq_bind,Option.bind,h]
  have start := hr.start
  cases r with
  | nil => rfl
  | cons c t =>
    have ne : c ≠ ':' := by simpa using start
    simp [ne]

private theorem initial (w r : Chars) :
    paragraph (lines w r) #[] 0 ⟨definition w,0⟩ {} =
    let a := definitions {} (String.mk (definition w))
    (if a.2.isEmpty then none else some (.para a.2),1,a.1) := by
  have h : paragraph (lines w r) #[] 0 ⟨definition w,0⟩ {} =
    let a := definitions {} (String.mk (definition w)).trimLeft
    (if a.2.isEmpty then none else some (.para a.2),1,a.1) := by
    simp only [paragraph,Std.Range.forIn_eq_forIn_range',show (lines w r).size = 3 from rfl,Std.Range.size,
      Nat.div_one,Nat.reduceAdd,Nat.reduceSub,List.range'_succ,List.forIn_cons, Id.bind_eq,
      show opening (view #[] (lines w r)[1]!) true = .blank from rfl]
    rfl
  rw [h,trimLeft]

private theorem first_instruction (w r : Chars) :
    instruction (lines w r) ⟨#[],0,none⟩ ⟨{},0,{}⟩ =
      let a := paragraph (lines w r) #[] 0 ⟨definition w,0⟩ {}
      .advance ⟨({} : Sequence).add a.1,a.2.1,a.2.2⟩ := by
  simp only [instruction, show (lines w r).size = 3 from rfl, show ¬ (0 ≥ 3) from by decide, ↓reduceIte]
  rw [show (Input.mk #[] 0 none).current (lines w r) 0 = ⟨⟨definition w,0⟩,none⟩ from rfl]
  rw [show opening ⟨⟨definition w,0⟩,none⟩ false = .text from op1 _]
  rfl

private theorem end_paragraph (w r : Chars) (hr : Valid r) (env : Refs) :
    paragraph (lines w r) #[] 2 ⟨(footer r).toList,0⟩ env = (some (.para (footer r)),3,env) := by
  have e : definitions env (footer r) = (env,(footer r)) := by
    rw [definitions,consumeDefs_none _ (notDef r hr)]
    exact congrArg (env,·) (trimUses r hr).2
  simp only [paragraph,Std.Range.forIn_eq_forIn_range',show (lines w r).size = 3 from rfl,Std.Range.size,
    Nat.div_one,Nat.reduceAdd,Nat.reduceSub,List.range'_zero,List.forIn_nil,Id.bind_eq,show (String.mk (footer r).toList).trimLeft = (footer r) from (trimUses r hr).1]
  change (if (definitions env (footer r)).2.isEmpty then none else some (Block.para (definitions env (footer r)).2),3,(definitions env (footer r)).1) = _
  rw [e]; rfl

private def root : Input := ⟨#[],0,none⟩

private theorem after (w r : Chars) (hr : Valid r) (descend : Input → Cursor → Cursor)
    (seq : Sequence) (env : Refs) :
    drive (lines w r) root descend 2 ⟨seq,1,env⟩ =
    ⟨(if seq.seen then {seq with gap := true} else seq).add (some (.para (footer r))),3,env⟩ := by
  let t := if seq.seen then {seq with gap := true} else seq
  have one : instruction (lines w r) root ⟨seq,1,env⟩ = .advance ⟨t,2,env⟩ := by rfl
  have two : instruction (lines w r) root ⟨t,2,env⟩ = .advance ⟨t.add (some (.para (footer r))),3,env⟩ := by
    simp only [instruction,show (lines w r).size = 3 from rfl,show ¬ (2 ≥ 3) from by decide,↓reduceIte]
    rw [show root.current (lines w r) 2 = ⟨⟨(footer r).toList,0⟩,none⟩ from rfl]
    rw [show opening ⟨⟨(footer r).toList,0⟩,none⟩ false = .text from op1 _]
    simp only [show (none : Option Frame).isSome = false from rfl,Bool.false_eq_true,
      ↓reduceIte,show root.path = #[] from rfl,end_paragraph w r hr]
  rw [drive,one]
  change drive (lines w r) root descend 1 ⟨t,2,env⟩ = _
  rw [drive,two]
  rfl

private theorem blocks_with (w r : Chars) (hw : Parens w) (hr : Valid r) :
    blocks (normalize (whole w r)) =
    if Dyck w then ([.para (footer r)],refs w)
    else ([.para (String.mk (definition w)),.para (footer r)],{}) := by
  rw [normalized w r hw hr]
  let out := run (splitSource (whole w r)) root ((whole w r).length+1)
    (splitSource (whole w r)).size ⟨{},0,{}⟩
  change (out.seq.finish.reverse,out.refs) = _
  unfold out
  rw [line_input w r hw hr,show (lines w r).size = 3 from rfl,run,drive]
  have step := first_instruction w r
  change instruction (lines w r) root _ = _ at step
  rw [step,initial]
  have de : definitions {} (String.mk (definition w)) =
      if Dyck w then (refs w,"") else ({},String.mk (definition w)) := by
    simp only [definitions,show (String.mk (definition w)).toList = definition w from rfl,
      consumeDefs_eq w hw]
    split
    · have empty : "".trim = "" := by
        simp (config := {decide := true}) [String.trim,String.toSubstring,Substring.trim,
          Substring.takeWhileAux,Substring.takeRightWhileAux,Substring.toString,String.extract]
      exact congrArg (refs w,·) empty
    · exact congrArg (({} : Refs),·) (trim w hw)
  rw [de]
  have nonempty : (String.mk (definition w)).isEmpty = false := by
    change decide ((⟨bytes ('[' :: 'x' :: ']' :: ':' :: ' ' :: 'p' :: w)⟩ : String.Pos) = 0) = false
    simp only [decide_eq_false_iff_not,ne_eq]
    intro h
    have e := congrArg String.Pos.byteIdx h
    change bytes ('[' :: 'x' :: ']' :: ':' :: ' ' :: 'p' :: w) = 0 at e
    rw [bytes,String.utf8ByteSize.go] at e
    have := Char.utf8Size_pos '['; omega
  by_cases h : Dyck w
  · simp only [if_pos h,show "".isEmpty = true from rfl,↓reduceIte,after w r hr]
    rfl
  · simp only [if_neg h,nonempty,Bool.false_eq_true,↓reduceIte,after w r hr]
    rfl


private theorem blocks_eq (w : Chars) (hw : Parens w) :
    blocks (normalize (source w)) =
    if Dyck w then ([.para uses],refs w)
    else ([.para (String.mk (definition w)),.para uses],{}) := by
  apply blocks_with w " [x] [x]".toList hw
  exact ⟨by decide,by decide, " [x] [x".toList,']',rfl,by decide⟩

/-- The explicit destinations may be arbitrary parenthesis words, independently
of one another and of the tested definition. Only the first line is tested for balance. -/
theorem direct_blocks (w u v : Chars) (hw : Parens w) (hu : Parens u) (hv : Parens v) :
    CM.blocks (normalize (Direct.source w u v)) =
    if Dyck w then ([.para (Direct.uses u v)],({} : Refs).insertIfNew "x" (target w))
    else ([.para (String.mk (definition w)),.para (Direct.uses u v)],{}) := by
  apply blocks_with w (Direct.after u ++ "[x]".toList ++ Direct.after v) hw
  refine ⟨?_,?_,Direct.after u ++ "[x]".toList ++ "(<p".toList ++ v ++ ['>'],')',?_,by decide⟩
  · intro c h
    have clean_after (xs : Chars) (hx : Parens xs) (h : c ∈ Direct.after xs) :
        c ≠ '\r' ∧ c ≠ '\x00' ∧ c ≠ '\n' := by
      simp only [Direct.after,List.mem_append] at h
      rcases h with (h | h) | h
      · exact (by decide : ∀ a ∈ "(<p".toList, a ≠ '\r' ∧ a ≠ '\x00' ∧ a ≠ '\n') c h
      · rcases hx c h with rfl|rfl <;> decide
      · exact (by decide : ∀ a ∈ ">)".toList, a ≠ '\r' ∧ a ≠ '\x00' ∧ a ≠ '\n') c h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact clean_after u hu h
    · exact (by decide : ∀ a ∈ "[x]".toList, a ≠ '\r' ∧ a ≠ '\x00' ∧ a ≠ '\n') c h
    · exact clean_after v hv h
  · exact (by decide : some '(' ≠ some ':')
  · simp only [Direct.after,show ">)".toList = ['>',')'] from rfl,List.append_assoc]
    rfl

open InlineGrammar

private theorem useLink (w r : Chars) (hr : r = [] ∨ ∃ t, r = ' ' :: t) :
    derive linkRules ⟨refs w,'[' :: 'x' :: ']' :: r,r⟩ = some (target w,r,']') := by
  have hit : (refs w)["x"]? = some (target w) := by
    simp [refs,Std.HashMap.getElem?_insertIfNew]
  have skip : inlineTarget r = none := by rcases hr with rfl|⟨_,rfl⟩ <;> rfl
  have noLabel : label r = none := by rcases hr with rfl|⟨_,rfl⟩ <;> rfl
  simp only [derive,linkRules,rule,List.findSome?_cons,reference,skip,noLabel,useLabel,
    Option.bind_eq_bind,Option.bind,hit,beq_self_eq_true,guard,↓reduceIte]
  rcases hr with rfl|⟨_,rfl⟩ <;> rfl

private def openState (w r : Chars) (n i : Nat) (xs : Stack) : State :=
  { refs := refs w, rest := ']' :: r, prev := 'x',
    height := n+2, epoch := i,
    items := .node (.text "x") :: .node (.text "[") :: xs,
    brackets := [⟨'[' :: 'x' :: ']' :: r,n,false,i⟩] }

private def closed (w r : Chars) (n i : Nat) (xs : Stack) : State :=
  { refs := refs w, rest := r, prev := ']',
    height := n+1, epoch := i+1,
    items := .node (.link (target w) [.text "x"]) :: xs }

private theorem close_step (w r : Chars) (hr : r = [] ∨ ∃ t, r = ' ' :: t)
    (n i : Nat) (xs : Stack) :
    derive productions (openState w r n i xs) = some (closed w r n i xs) := by
  apply first_iff.mp
  unfold productions
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
    (.skip ?_ (.skip rfl (.hit ?_))))))))
  · rcases hr with rfl|⟨_,rfl⟩ <;> rfl
  · simp only [rule,closeBracket,openState,beq_self_eq_true,bne_self_eq_false,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,useLink w r hr,Nat.add_sub_cancel_left]
    rfl

private theorem uses_inline (w : Chars) :
    [Tree.para (inlines (refs w) uses)] = doc w := by
  change [Tree.para (resolve (InlineGrammar.scan 9 (openState w " [x] [x]".toList 0 0 [])).items)] = _
  rw [InlineGrammar.scan,close_step w " [x] [x]".toList (.inr ⟨"[x] [x]".toList,rfl⟩)]
  let l := Item.node (.link (target w) [.text "x"])
  let sp := Item.node (.text " ")
  change [Tree.para (resolve (InlineGrammar.scan 5 (openState w " [x]".toList 2 1 [sp,l])).items)] = _
  rw [InlineGrammar.scan,close_step w " [x]".toList (.inr ⟨"[x]".toList,rfl⟩)]
  change [Tree.para (resolve (InlineGrammar.scan 1 (openState w [] 4 2 [sp,l,sp,l])).items)] = _
  rw [InlineGrammar.scan,close_step w _ (.inl rfl)]
  rfl

theorem bindings (w : Chars) (hw : Parens w) (hd : Dyck w) :
    (blocks (normalize (source w))).2 = ({} : Refs).insertIfNew "x" (target w) := by
  rw [blocks_eq w hw,if_pos hd]
  rfl

theorem parse_yes (w : Chars) (hw : Parens w) (hd : Dyck w) : CM.parse (source w) = doc w := by
  rw [parse,blocks_eq w hw,if_pos hd]
  simp only [List.map_cons,List.map_nil,resolveBlock]
  exact uses_inline w

theorem parse_no (w : Chars) (hw : Parens w) (hd : ¬ Dyck w) :
    CM.parse (source w) = [.para (inlines {} (String.mk (definition w))),.para (inlines {} uses)] := by
  rw [parse,blocks_eq w hw,if_neg hd]
  simp only [List.map_cons,List.map_nil,resolveBlock]

theorem parse_iff (w : Chars) (hw : Parens w) :
    (∃ xs, CM.parse (source w) = [.para xs]) ↔ Dyck w := by
  by_cases h : Dyck w
  · rw [parse_yes w hw h]
    exact iff_of_true ⟨_,rfl⟩ h
  · rw [parse_no w hw h]
    simp [h]

end CM.Whole.Triplicate
