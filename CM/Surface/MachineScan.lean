import CM.Surface.Tokens
import CM.Surface.MachineEmph
import CM.InlineProof

/-!
# The scanner for encoded stack/counter programs

Ordinary brackets increment and decrement a saturating counter. At a
zero-test, a nonempty bracket stack forces an actual link. If the stack
was empty the entire close and its following destination are literal.
Escaped periods isolate all delimiter actions. The proof works on the
ordinary first-success scanner without a bound on the program length.
-/
namespace CM.Surface.Machine
open InlineGrammar

set_option maxRecDepth 2500
set_option maxHeartbeats 1500000

private theorem direct (cs : Chars) :
    inlineTarget ('(' :: 'p' :: ')' :: cs) = some (⟨"p",""⟩,cs) := by
  open PEG in
    have pre (xs : Chars) : (seq (ch '(') Lex.gap).tail? ('(' :: 'p' :: xs) =
        some ('p' :: xs) := by
      simp (config := {decide := true}) [Lex.gap,Lex.hspace,Lex.hspaces,ch,oneOf,opt,run,
        repeatWith,chain,tail?,String.contains,String.any,String.anyAux]
    have noTitle : Lex.gap₁.tail? (')' :: cs) = none := by
      simp (config := {decide := true}) [Lex.gap₁,Lex.hspace,Lex.hspaces,ch,oneOf,opt,plus,
        run,repeatWith,chain,tail?,String.contains,String.any,String.anyAux]
    have final : Lex.inlineEnd.tail? (')' :: cs) = some cs := by
      simp (config := {decide := true}) [Lex.inlineEnd,Lex.gap,Lex.hspace,Lex.hspaces,ch,oneOf,
        opt,run,repeatWith,chain,tail?,String.contains,String.any,String.anyAux]
    have dest : Lex.destination ('p' :: ')' :: cs) = some ("p",')' :: cs) := by
      simp [Lex.destination,derive,rule,show Lex.angled ('p' :: ')' :: cs) = none by rfl,
        Lex.bare,show Lex.balanced ('p' :: ')' :: cs) 0 0 false = some (1,')' :: cs) from rfl,
        guard]
      exact unescape_literal ['p'] (by decide) (by decide)
    simp [inlineTarget,pre,Lex.inlineBody,show (ch ')').tail? ('p' :: ')' :: cs) = none by rfl,
      dest,Lex.finish,noTitle,final,derive,rule]

private theorem no_reference (raw rest : Chars) : reference ⟨{},raw,rest⟩ = none := by
  simp only [reference,Option.bind_eq_bind]
  split
  · simp
  · cases label raw <;> simp [Option.bind_eq_bind,guard]

private theorem literal_close (raw cs : Chars) :
    derive linkRules ⟨{},raw,'\\' :: cs⟩ = none := by
  simp [derive,linkRules,rule,show inlineTarget ('\\' :: cs) = none from rfl,no_reference]

private theorem direct_close (raw cs : Chars) :
    derive linkRules ⟨{},raw,'(' :: 'p' :: ')' :: cs⟩ = some (⟨"p",""⟩,cs,')') := by
  simp [derive,linkRules,rule,direct]

private def Bad (xs : Stack) : Prop :=
  ∃ v : CM.Inline, Item.node v ∈ xs ∧ safe v = false

private theorem Bad.cons {xs : Stack} (h : Bad xs) (i : Item) : Bad (i :: xs) := by
  obtain ⟨v,hv,bad⟩ := h
  exact ⟨v,List.mem_cons_of_mem _ hv,bad⟩

/-- Each action either grows the stack or leaves a link or image on top.
In particular a later close cannot hide a failed zero-test. -/
private theorem bad_step {s t : State} (h : derive productions s = some t) (hs : Bad s.items) :
    Bad t.items := by
  obtain ⟨before,r,after,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have hr : r ∈ productions := by rw [eq]; simp
  simp only [productions,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change escapeRule s = some t at hit
    unfold escapeRule at hit
    split at hit
    · split at hit
      · cases hit; exact hs.cons _
      · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
        cases e; exact hs.cons _
    · contradiction
  · change entityRule s = some t at hit
    unfold entityRule at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.cons _
    · contradiction
  · change codeRule s = some t at hit
    unfold codeRule at hit
    split at hit
    · split at hit
      split at hit <;> cases hit <;> exact hs.cons _
    · contradiction
  · change autoRule s = some t at hit
    unfold autoRule at hit
    split at hit
    · obtain ⟨⟨_,_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.cons _
    · contradiction
  · change htmlRule s = some t at hit
    unfold htmlRule at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.cons _
    · contradiction
  · change delimiterRule s = some t at hit
    unfold delimiterRule at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.cons _
    · contradiction
  · change openBracket true s = some t at hit
    unfold openBracket at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.cons _
    · contradiction
  · change openBracket false s = some t at hit
    unfold openBracket at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.cons _
    · contradiction
  · change closeBracket s = some t at hit
    unfold closeBracket at hit
    split at hit
    · split at hit
      · rename_i b older _
        dsimp only at hit
        split at hit
        · cases hit; exact hs.cons _
        · split at hit
          · cases hit
            refine ⟨_,List.mem_cons_self,?_⟩
            cases b.image <;> simp [safe]
          · cases hit; exact hs.cons _
      · contradiction
    · contradiction
  · change breakRule s = some t at hit
    unfold breakRule at hit
    split at hit
    split at hit
    · cases hit; exact hs.cons _
    · contradiction
  · change textRule s = some t at hit
    unfold textRule at hit
    split at hit
    · cases hit; exact hs.cons _
    · contradiction

private theorem bad_end {s t : State} (h : Derives s t) (hs : Bad s.items) : Bad t.items := by
  induction h with
  | done => exact hs
  | step p _ ih => exact ih (bad_step (first_iff.mp p) hs)


private abbrev Brackets := List (Chars × Nat)

private def atPos (bs : Brackets) (xs : Stack) (n : Nat) (cs : Chars) (prev : Char := '.') :
    State :=
  { refs := {}, rest := cs, prev, items := xs, height := n,
    brackets := bs.map (fun b => ⟨b.1,b.2,false,0⟩) }

private def spelling (w : List Op) := w.flatMap token ++ ['z']

private theorem escape (bs : Brackets) (xs : Stack) (n : Nat) (cs : Chars) (prev : Char)
    {t : State} (h : Derives (atPos bs (.node (.text ".") :: xs) (n+1) cs) t) :
    Derives (atPos bs xs n ('\\' :: '.' :: cs) prev) t := by
  exact .step (first_iff.mpr rfl) h

private def lit (s : String) := Item.node (.text s)

private def Outcome (w : List Op) (k : Nat) (xs : Stack) (t : State) : Prop :=
  if (runCounter k w).isSome then ∃ ys, Tape w ys ∧ t.items.reverse = xs.reverse ++ ys
  else Bad t.items

private theorem prepend {w : List Op} {k l : Nat} {xs more : Stack} {t : State} {op : Op}
    (eq : runCounter k (op :: w) = runCounter l w)
    (head : Tape [op] more.reverse)
    (tail : Outcome w l (more ++ xs) t) : Outcome (op :: w) k xs t := by
  unfold Outcome at *
  rw [eq]
  split at tail
  · rename_i ok
    rw [if_pos ok]
    obtain ⟨ys,hy,e⟩ := tail
    exact ⟨_,head.append hy,by rw [e,List.reverse_append,List.append_assoc]⟩
  · rename_i h
    rw [if_neg h]
    exact tail

private theorem post (bs : Brackets) (xs : Stack) (n : Nat) (cs : Chars) (prev : Char)
    {t : State} (h : Derives (atPos bs (lit "." :: lit "a" :: xs) (n+2) cs) t) :
    Derives (atPos bs xs n ('a' :: '\\' :: '.' :: cs) prev) t := by
  exact .step (first_iff.mpr rfl) (escape bs (lit "a" :: xs) (n+1) cs 'a' h)

private theorem opening (bs : Brackets) (xs : Stack) (n : Nat) (cs : Chars) (b : Bool)
    {t : State} (h : Derives (atPos bs (lit "." :: lit "a" :: .run (opener b) :: xs)
      (n+3) cs) t) :
    Derives (atPos bs xs n (token (.push b) ++ cs)) t := by
  have next := post bs (.run (opener b) :: xs) (n+1) cs (marker b) h
  cases b <;> exact .step (first_iff.mpr rfl) next

private theorem closing (bs : Brackets) (xs : Stack) (n : Nat) (cs : Chars) (b : Bool)
    {t : State} (h : Derives (atPos bs (lit "." :: .run (closer b) :: lit "a" :: xs)
      (n+3) cs) t) :
    Derives (atPos bs xs n (token (.pop b) ++ cs)) t := by
  have next := escape bs (.run (closer b) :: lit "a" :: xs) (n+2) cs (marker b) h
  have endStep : Derives
      (atPos bs (lit "a" :: xs) (n+1) (marker b :: '\\' :: '.' :: cs) 'a') t := by
    cases b <;> exact .step (first_iff.mpr rfl) next
  cases b <;> exact .step (first_iff.mpr rfl) endStep


private theorem decrement (bs : Brackets) (xs : Stack) (n : Nat) (cs : Chars)
    {t : State} (h : Derives (atPos bs.tail (lit "." :: lit "]" :: xs) (n+2) cs) t) :
    Derives (atPos bs xs n (token .dec ++ cs)) t := by
  apply Derives.step _ (escape bs.tail (lit "]" :: xs) (n+1) cs ']' h)
  cases bs with
  | nil => exact first_iff.mpr rfl
  | cons b older =>
    unfold productions
    refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
      (.skip rfl (.skip rfl (.hit ?_))))))))
    change closeBracket (atPos (b :: older) xs n (']' :: '\\' :: '.' :: cs)) =
      some (atPos older (lit "]" :: xs) (n+1) ('\\' :: '.' :: cs) ']')
    simp only [atPos,closeBracket,List.map_cons,beq_self_eq_true,bne_self_eq_false,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,literal_close]
    rfl

private theorem failed (b : Chars × Nat) (bs : Brackets) (xs : Stack) (n : Nat)
    (cs : Chars) : ∃ t, Derives (atPos (b :: bs) xs n (token .zero ++ cs)) t ∧ Bad t.items := by
  let link := CM.Inline.link ⟨"p",""⟩ (resolve (xs.take (n - b.2 - 1)))
  let next := {atPos bs (.node link :: xs.drop (n-b.2)) (b.2+1) ('\\' :: '.' :: cs) ')' with
    epoch := 1}
  have step : derive productions (atPos (b :: bs) xs n (token .zero ++ cs)) = some next := by
    change derive productions (atPos (b :: bs) xs n
      (']' :: '(' :: 'p' :: ')' :: '\\' :: '.' :: cs)) = _
    have close : closeBracket (atPos (b :: bs) xs n
        (']' :: '(' :: 'p' :: ')' :: '\\' :: '.' :: cs)) = some next := by
      simp only [atPos,closeBracket,List.map_cons,beq_self_eq_true,bne_self_eq_false,
        Bool.and_false,Bool.false_eq_true,↓reduceIte,direct_close]
      rfl
    apply first_iff.mp
    unfold productions
    exact .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
      (.skip rfl (.skip rfl (.hit close))))))))
  have finish := scan_derives (s := next) (Nat.le_refl _)
  exact ⟨_,.step (first_iff.mpr step) finish,
    bad_end finish ⟨link,List.mem_cons_self,by simp [link,safe]⟩⟩


/-- The initial bracket stack records exactly the previously opened
brackets. No epoch need be stored before the first failed zero-test. -/
private theorem scan_ops (w : List Op) (bs : Brackets) (xs : Stack) (n : Nat) :
    ∃ t, Derives (atPos bs xs n (spelling w)) t ∧ Outcome w bs.length xs t := by
  induction w generalizing bs xs n with
  | nil =>
    refine ⟨atPos bs (lit "z" :: xs) (n+1) [] 'z',.step (first_iff.mpr rfl) (.done rfl),?_⟩
    simp only [Outcome,runCounter,Option.isSome_some,if_true]
    exact ⟨[lit "z"],.node (by decide) .nil,List.reverse_cons⟩
  | cons op w ih =>
    rw [show spelling (op :: w) = token op ++ spelling w by simp [spelling]]
    cases op with
    | push c =>
      let added := [lit ".",lit "a",.run (opener c)]
      obtain ⟨t,h,ok⟩ := ih bs (added ++ xs) (n+3)
      refine ⟨t,opening _ _ _ _ c h,prepend (more := added) rfl ?_ ok⟩
      exact .push c (.node (by decide) (.node (by decide) .nil))
    | pop c =>
      let added := [lit ".",.run (closer c),lit "a"]
      obtain ⟨t,h,ok⟩ := ih bs (added ++ xs) (n+3)
      refine ⟨t,closing _ _ _ _ c h,prepend (more := added) rfl ?_ ok⟩
      exact .node (by decide) (.pop c (.node (by decide) .nil))
    | inc =>
      let added := [lit ".",lit "["]
      let next := (token .inc ++ spelling w,n) :: bs
      obtain ⟨t,h,ok⟩ := ih next (added ++ xs) (n+2)
      refine ⟨t,?_,prepend (more := added) rfl ?_ ok⟩
      · exact .step (first_iff.mpr rfl)
          (escape next (lit "[" :: xs) (n+1) (spelling w) '[' h)
      · exact .inc (.node (by decide) (.node (by decide) .nil))
    | dec =>
      let added := [lit ".",lit "]"]
      obtain ⟨t,h,ok⟩ := ih bs.tail (added ++ xs) (n+2)
      refine ⟨t,decrement _ _ _ _ h,prepend (more := added) ?_ ?_ ok⟩
      · rw [runCounter,List.length_tail]
      · exact .dec (.node (by decide) (.node (by decide) .nil))
    | zero =>
      cases bs with
      | nil =>
        let added := [lit ".",lit "](p)"]
        obtain ⟨t,h,ok⟩ := ih [] (added ++ xs) (n+2)
        refine ⟨t,?_,prepend (more := added) rfl ?_ ok⟩
        · exact .step (first_iff.mpr rfl)
            (escape [] (lit "](p)" :: xs) (n+1) (spelling w) ')' h)
        · exact .zero (.node (by decide) (.node (by decide) .nil))
      | cons b bs =>
        obtain ⟨t,h,f⟩ := failed b bs xs n (spelling w)
        exact ⟨t,h,by simpa [Outcome,runCounter] using f⟩

/-- Characterization of both modes of the real scan. The tape starts
with the escaped period, and ends in the final literal z. -/
theorem scan_program (w : List Op) :
    ∃ xs, CM.inlines {} (String.mk (program w)) = resolve xs ∧
      (if (runCounter 0 w).isSome then Tape w xs.reverse
       else ∃ v, Item.node v ∈ xs ∧ safe v = false) := by
  obtain ⟨t,h,ok⟩ := scan_ops w [] [lit "."] 1
  have start := escape [] [] 0 (spelling w) '\n' h
  refine ⟨t.items,inlines_iff.mpr ⟨t,start,rfl⟩,?_⟩
  simp only [Outcome,List.length_nil] at ok
  split at ok
  · rename_i yes
    rw [if_pos yes]
    obtain ⟨ys,hys,e⟩ := ok
    rw [e]
    exact .node (by decide) hys
  · rename_i no
    rw [if_neg no]
    exact ok


theorem safe_iff (w : List Op) :
    safeList (CM.inlines {} (String.mk (program w))) = true ↔ Valid w := by
  obtain ⟨xs,e,h⟩ := scan_program w
  rw [e,Valid]
  split at h
  · rename_i yes
    simpa only [yes,and_true,List.reverse_reverse] using h.resolve_iff
  · rename_i no
    obtain ⟨v,hv,bad⟩ := h
    simp [reject_node hv bad,no]

end CM.Surface.Machine
