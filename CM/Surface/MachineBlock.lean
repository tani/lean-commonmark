import CM.Surface.Tokens
import CM.Whole.Triplicate

/-! The command encoding forms exactly one untrimmed paragraph, for every
choice of commands. No block or reference decisions introduce extra tests. -/
namespace CM.Surface.Machine
open BlockGrammar Whole.Triplicate

private abbrev plain (c : Char) := c ≠ '\r' ∧ c ≠ '\x00' ∧ c ≠ '\n'

private theorem symbols (op : Op) : ∀ c ∈ token op, plain c := by
  cases op <;> first | decide | cases ‹Bool› <;> decide

private theorem clean (w : List Op) : ∀ c ∈ program w, plain c := by
  intro c hc
  simp only [program,List.mem_append,List.mem_flatMap,List.mem_singleton] at hc
  rcases hc with (h|⟨op,_,h⟩)|rfl
  · exact (by decide : ∀ c ∈ ['\\','.'], plain c) c h
  · exact symbols op c h
  · decide

private theorem normalized (w : List Op) :
    normalize (String.mk (program w)) = String.mk (program w) :=
  normalize_clean fun c h => ⟨(clean w c h).1,(clean w c h).2.1⟩

private theorem line_input (w : List Op) :
    splitSource (String.mk (program w)) = #[program w] := by
  change splitLines (w.flatMap token ++ ['z']) ['.','\\'] #[] = _
  have ok : '\n' ∉ w.flatMap token ++ ['z'] := by
    intro h
    exact (clean w '\n' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).2.2 rfl
  rw [final_line _ _ _ (by simp) ok]
  rfl

private theorem trim_program (w : List Op) :
    let s := String.mk (program w)
    s.trimLeft = s ∧ s.trim = s := by
  let cs := '.' :: (w.flatMap token ++ ['z'])
  let s := String.mk ('\\' :: cs)
  have left : Substring.takeWhileAux s s.endPos Char.isWhitespace 0 = 0 := by
    rw [Substring.takeWhileAux]
    split
    · rw [if_neg (by exact Bool.false_ne_true)]
    · rfl
  have last : (s.get (s.prev s.endPos)).isWhitespace = false := by
    have e : s = String.mk ((['\\','.'] ++ w.flatMap token) ++ ['z']) := rfl
    rw [e,prev_get]; rfl
  have right : Substring.takeRightWhileAux s 0 Char.isWhitespace s.endPos = s.endPos := by
    rw [Substring.takeRightWhileAux]
    split
    · simp only [last,Bool.not_false,↓reduceIte]
    · rfl
  let i := Substring.takeWhileAux s s.endPos Char.isWhitespace 0
  change s.extract i s.endPos = s ∧
    s.extract i (Substring.takeRightWhileAux s i Char.isWhitespace s.endPos) = s
  rw [show i = 0 from left,right]
  exact ⟨extract_string '\\' cs,extract_string '\\' cs⟩

private theorem start (cs : Chars) :
    opening ⟨⟨'\\' :: cs,0⟩,none⟩ false = .text := by
  let v : View := ⟨⟨'\\' :: cs,0⟩,none⟩
  change (derive openingRules ⟨v,'\\' :: cs,0,false⟩).getD .text = _
  apply Eq.trans (b := (some Opening.text).getD .text) _ rfl
  apply congrArg (fun x : Option Opening => x.getD .text)
  apply first_iff.mp
  unfold openingRules
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
    (.skip rfl (.skip ?_ (.skip ?_ (.hit rfl)))))))))
  · have h : "-_*".contains '\\' = false := by
      simp (config := {decide := true}) [String.contains,String.any,String.anyAux]
    simp [rule,h,guard]
  · have m : marker v.line = none := by
      have hy : "-+*".contains '\\' = false := by
        simp (config := {decide := true}) [String.contains,String.any,String.anyAux]
      have d : ((('\\' :: cs).take 10).takeWhile Char.isDigit) = [] := by rfl
      simp only [marker,derive,markerRules,rule,List.findSome?_cons,
        show (v.line.strip 3).chars = '\\' :: cs from rfl,List.head?_cons,
        Option.bind_eq_bind,Option.bind,hy,d]
      rfl
    simp [rule,m,guard]

private theorem para (w : List Op) :
    paragraph #[program w] #[] 0 ⟨program w,0⟩ {} =
      (some (.para (String.mk (program w))),1,{}) := by
  let s := String.mk (program w)
  have nd : refDef s.toList = none := by rfl
  have e : definitions {} s = ({},s) := by
    rw [definitions,consumeDefs_none _ nd]
    exact congrArg (({} : Refs),·) (trim_program w).2
  simp only [paragraph,Std.Range.forIn_eq_forIn_range',show #[program w].size = 1 from rfl,
    Std.Range.size,Nat.div_one,Nat.reduceAdd,Nat.reduceSub,List.range'_zero,List.forIn_nil,
    Id.bind_eq,(trim_program w).1]
  change (if (definitions {} s).2.isEmpty then none else some (Block.para (definitions {} s).2),
    1,(definitions {} s).1) = _
  rw [e]
  rfl

theorem blocks_program (w : List Op) :
    CM.blocks (normalize (String.mk (program w))) =
      ([.para (String.mk (program w))],{}) := by
  let x : Input := ⟨#[],0,none⟩
  have step : instruction #[program w] x ⟨{},0,{}⟩ =
      .advance ⟨({} : Sequence).add (some (.para (String.mk (program w)))),1,{}⟩ := by
    simp only [instruction,show #[program w].size = 1 from rfl,show ¬ (0 ≥ 1) from by decide,↓reduceIte]
    rw [show x.current #[program w] 0 = ⟨⟨program w,0⟩,none⟩ from rfl]
    rw [show opening ⟨⟨program w,0⟩,none⟩ false = .text from start _]
    simp only [show (none : Option Frame).isSome = false from rfl,Bool.false_eq_true,
      ↓reduceIte,show x.path = #[] from rfl,para]
  rw [normalized]
  let s := String.mk (program w)
  let out := run (splitSource s) x (s.length+1) (splitSource s).size ⟨{},0,{}⟩
  change (out.seq.finish.reverse,out.refs) = _
  unfold out
  rw [show splitSource s = #[program w] from line_input w,show #[program w].size = 1 from rfl,
    run,drive,step]
  rfl

theorem parse_program (w : List Op) :
    CM.parse (String.mk (program w)) = [.para (CM.inlines {} (String.mk (program w)))] := by
  rw [CM.parse,blocks_program]
  simp only [List.map_cons,List.map_nil,resolveBlock]

end CM.Surface.Machine
