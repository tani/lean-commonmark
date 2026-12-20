import CM.Surface.FenceTree
import CM.Whole.Triplicate

/-!
# A single code block characterizes the positive fence family

After an early closer the suffix still contains x. Skipping blank
lines must then hit a new nonempty paragraph or another fence. In
either case the finished document contains at least two blocks.
Only the shape of the tree is required for this observation.
-/
namespace CM.Surface.FenceIG
open BlockGrammar Multi Whole.Triplicate

private def Short (l : Chars) : Prop := l = ['~'] ∨ l = ['~','~'] ∨ l = ['x']

private theorem text_open (l : Chars) (short : Short l) (b : Bool) :
    opening ⟨⟨l,0⟩,none⟩ b = .text := by
  let v : View := ⟨⟨l,0⟩,none⟩
  have strip : v.line.strip 4 = v.line := by rcases short with rfl | rfl | rfl <;> rfl
  change opening v b = _
  rw [opening,strip]
  apply Eq.trans (b := (some Opening.text).getD .text) _ rfl
  apply congrArg (fun x : Option Opening => x.getD .text)
  apply first_iff.mp
  unfold openingRules
  refine .skip ?_ (.skip rfl (.skip ?_ (.skip ?_ (.skip ?_ (.skip ?_
    (.skip ?_ (.skip ?_ (.skip ?_ (.hit rfl)))))))))
  all_goals rcases short with rfl | rfl | rfl <;> cases b <;> try rfl
  all_goals simp (config := {decide := true}) [v,rule,marker,markerRules,derive,guard,
    String.contains,String.any,String.anyAux,Line.strip,stripColumns,space]

private theorem fence_interrupt (n : Nat) (hn : 3 ≤ n) :
    opening ⟨fLine n, none⟩ true = .fence (fHeader n) := by
  have same : (ticks n).takeWhile (· == '~') = ticks n := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => simp [ticks, List.replicate_succ, List.takeWhile] at ih ⊢
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at *
  change (derive openingRules ⟨⟨fLine (t+3),none⟩, ticks (t+3),0,true⟩).getD _ = _
  apply Eq.trans (b := (some (Opening.fence (fHeader (t+3)))).getD .text) _ rfl
  apply congrArg (fun x : Option Opening => x.getD .text)
  apply first_iff.mp
  unfold openingRules
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.hit ?_))))
  have head : (ticks (t+3)).head? = some '~' := rfl
  simp only [rule,head,Option.bind_eq_bind,Option.bind,same]
  simp [ticks,guard,fHeader]

private theorem classify (n : Nat) (ms : List Nat) (i : Nat) :
    let v := view #[] (multiLines n ms)[i]!
    (opening v true = .text ∧ Short v.line.chars) ∨
    opening v true = .blank ∨ ∃ f, opening v true = .fence f := by
  suffices allowed : Short (multiLines n ms)[i]! ∨ (multiLines n ms)[i]! = [] ∨
      ∃ k, 3 ≤ k ∧ (multiLines n ms)[i]! = ticks k by
    change (opening ⟨⟨_,0⟩,none⟩ true = _ ∧ Short (multiLines n ms)[i]!) ∨
      opening ⟨⟨_,0⟩,none⟩ true = _ ∨ ∃ f, opening ⟨⟨_,0⟩,none⟩ true = .fence f
    rcases allowed with h|h|⟨k,hk,h⟩
    · exact .inl ⟨text_open _ h _,h⟩
    · rw [h]; exact .inr (.inl rfl)
    · rw [h]; exact .inr (.inr ⟨_,fence_interrupt _ hk⟩)
  by_cases hi : i < (multiLines n ms).size
  · rw [getElem!_pos (multiLines n ms) i hi]
    have mem := Array.getElem_mem hi
    rw [← Array.mem_toList] at mem
    simp only [multiLines,List.toList_toArray,List.mem_cons,List.mem_append,List.mem_map,
      List.not_mem_nil,or_false] at mem
    unfold multiLines
    have kt (k : Nat) : Short (ticks k) ∨ ticks k = [] ∨ ∃ j, 3 ≤ j ∧ ticks k = ticks j := by
      match k with
      | 0 => exact .inr (.inl rfl)
      | 1 => exact .inl (.inl rfl)
      | 2 => exact .inl (.inr (.inl rfl))
      | i+3 => exact .inr (.inr ⟨_,by omega,rfl⟩)
    rcases mem with h|⟨k,_,h⟩|h
    · rw [h]; exact kt _
    · rw [← h]; exact kt _
    · exact .inl (.inr (.inr h))
  · rw [getElem!_neg (multiLines n ms) i hi];exact .inr (.inl rfl)


private def Good (s : String) : Prop :=
  (∃ c cs, s = String.mk (c :: cs) ∧ (c = '~' ∨ c = 'x')) ∧
  (∃ cs c, s = String.mk (cs ++ [c]) ∧ c.isWhitespace = false)

private theorem trim_good (s : String) (h : Good s) :
    s.trimLeft = s ∧ s.trim = s ∧ s.isEmpty = false := by
  obtain ⟨⟨c,cs,rfl,hc⟩,xs,z,e,hz⟩ := h
  let s := String.mk (c :: cs)
  have left : Substring.takeWhileAux s s.endPos Char.isWhitespace 0 = 0 := by
    rw [Substring.takeWhileAux]
    split
    · rw [if_neg (by rcases hc with rfl|rfl <;> exact Bool.false_ne_true)]
    · rfl
  have last : (s.get (s.prev s.endPos)).isWhitespace = false := by
    unfold s;rw [e,prev_get]; exact hz
  have right : Substring.takeRightWhileAux s 0 Char.isWhitespace s.endPos = s.endPos := by
    rw [Substring.takeRightWhileAux]
    split
    · simp only [last,Bool.not_false,↓reduceIte]
    · rfl
  let i := Substring.takeWhileAux s s.endPos Char.isWhitespace 0
  change s.extract i s.endPos = s ∧
    s.extract i (Substring.takeRightWhileAux s i Char.isWhitespace s.endPos) = s ∧ _
  rw [show i = 0 from left,right]
  refine ⟨extract_string c cs,extract_string c cs,?_⟩
  change decide ((⟨String.utf8ByteSize.go (c :: cs)⟩ : String.Pos) = 0) = false
  simp only [decide_eq_false_iff_not,ne_eq]
  intro he
  have b := congrArg String.Pos.byteIdx he
  change String.utf8ByteSize.go (c :: cs) = 0 at b
  rw [String.utf8ByteSize.go] at b
  have := Char.utf8Size_pos c; omega

private theorem cat_good (s t : String) (hs : Good s) (ht : Good t) :
    Good (s ++ "\n" ++ t) := by
  rcases hs.1 with ⟨c,cs,rfl,hc⟩
  rcases ht.2 with ⟨xs,x,rfl,hx⟩
  exact ⟨⟨c, cs ++ ['\n'] ++ (xs ++ [x]),rfl,hc⟩,
    ⟨(c :: cs) ++ ['\n'] ++ xs,x,congrArg String.mk (List.append_assoc _ _ _).symm,hx⟩⟩

private theorem join_good (ts : List String) (s : String) (hs : Good s)
    (ht : ∀ t ∈ ts, Good t) : Good (String.intercalate.go s "\n" ts) := by
  induction ts generalizing s with
  | nil => exact hs
  | cons t ts ih =>
    rw [String.intercalate.go]
    exact ih _ (cat_good _ _ hs (ht t (by simp))) (fun a ha => ht a (by simp [ha]))

private theorem defs (s : String) (hs : Good s) (env : Refs) :
    (definitions env s).2.isEmpty = false := by
  have nd : refDef s.toList = none := by
    rcases hs.1 with ⟨_,_,rfl,rfl|rfl⟩ <;> rfl
  obtain ⟨_,h,e⟩ := trim_good s hs
  rw [definitions,consumeDefs_none _ nd]
  change s.trim.isEmpty = false
  rw [h,e]

private theorem trimmed (l : Chars) (h : Short l) : Good (String.mk l).trimLeft := by
  have ok : Good (String.mk l) := by
    rcases h with rfl|rfl|rfl
    · exact ⟨⟨'~',[],rfl,.inl rfl⟩,[], '~',rfl,rfl⟩
    · exact ⟨⟨'~',['~'],rfl,.inl rfl⟩,['~'], '~',rfl,rfl⟩
    · exact ⟨⟨'x',[],rfl,.inr rfl⟩,[], 'x',rfl,rfl⟩
  rw [(trim_good _ ok).1]
  exact ok

private abbrev Acc := MProd (Option (Option Block × Nat × Refs))
  (MProd Refs (MProd (Array String) Nat))

private def inv (a : Acc) : Prop :=
  a.fst = none ∧ ∃ s ts, a.snd.snd.fst.toList = s :: ts ∧ Good s ∧ ∀ t ∈ ts, Good t

private theorem para (n : Nat) (ms : List Nat) (idx : Nat)
    (l : Chars) (h : Short l) (env : Refs) :
    (paragraph (multiLines n ms) #[] idx ⟨l,0⟩ env).1.isSome = true := by
  unfold paragraph
  apply range_invariant (P := fun v : Option Block × Nat × Refs => v.1.isSome = true) inv
  · exact ⟨rfl, _,[],rfl,trimmed l h,by simp⟩
  · intro i a ha
    rcases ha with ⟨_,s,ts,lines,hs,ht⟩
    simp only [Id.bind_eq,Id.pure_eq]
    rcases classify n ms i with ⟨opening,short⟩|blank|⟨f,fence⟩
    · rw [opening]
      refine ⟨rfl,s,ts ++ [(String.mk (view #[] (multiLines n ms)[i]!).line.chars).trimLeft],
        by simp [lines],hs,?_⟩
      intro t mem
      rcases List.mem_append.mp mem with ok | e
      · exact ht _ ok
      · rw [List.mem_singleton] at e
        exact e.symm ▸ trimmed _ short
    · rw [blank]
      exact ⟨rfl,s,ts,lines,hs,ht⟩
    · rw [fence]
      exact ⟨rfl,s,ts,lines,hs,ht⟩
  · rintro a ⟨noneYet,s,ts,lines,hs,ht⟩
    have ok := defs (String.intercalate "\n" (s::ts)) (join_good _ _ hs ht) a.snd.fst
    simp [noneYet,lines,ok]

private theorem remaining (n : Nat) (src : Source)
    (ms : List Nat) (i : Nat) (out : Array String)
    (rest : src.toList.drop (i+1) = ms.map ticks ++ [['x']])
    (long : ¬ ∀ m ∈ ms, m < n) :
    let b := literalBody (.fence (fHeader n)) src #[] 0 (fLine n) (ms.length+1) (i+1) out
    ∃ rs : List Nat, rs.length ≤ ms.length ∧ src.toList.drop b.2 = rs.map ticks ++ [['x']] := by
  induction ms generalizing i out with
  | nil => simp at long
  | cons m ms ih =>
    have e : src[i+1]! = ticks m := current_line rest
    have test : (fHeader n).closes ⟨ticks m, 0⟩ = decide (n ≤ m) := fence_closes n m
    have tail : src.toList.drop (i+2) = ms.map ticks ++ [['x']] := by
      rw [← List.tail_drop,rest];rfl
    rw [literal_step,e,test]
    by_cases h : n ≤ m
    · rw [if_pos (decide_eq_true h)]
      exact ⟨ms,by simp,tail⟩
    · rw [if_neg (by simpa using h)]
      have bad : ¬ ∀ k ∈ ms, k < n := by
        simpa [List.forall_mem_cons,Nat.lt_of_not_ge h] using long
      obtain ⟨rs,le,eq⟩ := ih (i+1) (out.push (String.mk (ticks m) ++ "\n")) tail bad
      exact ⟨rs,Nat.le_succ_of_le le,eq⟩

private theorem position (n : Nat) (ms : List Nat) (hn : 3 ≤ n) (long : ¬ ∀ m ∈ ms, m < n) :
    ∃ c : Cursor, instruction (multiLines n ms) root (root.beginAt {}) = .advance c ∧
      1 ≤ c.seq.done.length ∧ ∃ rs : List Nat, rs.length ≤ ms.length ∧
        (multiLines n ms).toList.drop c.pos = rs.map ticks ++ [['x']] := by
  have tail := remaining n (multiLines n ms) ms 0 #[] (by simp [multiLines]) long
  have head : (multiLines n ms)[0]! = ticks n :=
    current_line (xs := ms.map ticks ++ [['x']]) (by simp [multiLines])
  have v : root.current (multiLines n ms) 0 = ⟨fLine n,none⟩ := by
    change view #[] (multiLines n ms)[0]! = _
    rw [head];rfl
  have pos : ¬ (0 ≥ ms.length + 2) := by omega
  simp only [instruction, show (root.beginAt {}).pos = 0 from rfl,line_count,pos,
    ↓reduceIte,v,fence_opens n hn,Option.isSome_none,Bool.false_eq_true,emitLiteral]
  refine ⟨_,rfl,Nat.le_refl _,?_⟩
  unfold BlockGrammar.literal
  rw [line_count]
  exact tail

private theorem monotone (src : Source) (descend : Input → Cursor → Cursor)
    (fuel i : Nat) (s : Sequence) (env : Refs) (b : Block) (one : 1 ≤ s.done.length) :
    2 ≤ (drive src root descend fuel ⟨s.add (some b),i,env⟩).seq.finish.reverse.length := by
  have base := Nat.le_trans one (finish_suffix s).length_le
  have le := (drive_prefix src root descend fuel ⟨s.add (some b),i,env⟩).length_le
  rw [List.length_reverse] at le
  exact Nat.le_trans (Nat.succ_le_succ base) le

private theorem next_text (n : Nat) (ms : List Nat) (descend : Input → Cursor → Cursor)
    (fuel : Nat) (c : Cursor) (one : 1 ≤ c.seq.done.length)
    (l : Chars) (ls : List Chars) (short : Short l)
    (rest : (multiLines n ms).toList.drop c.pos = l :: ls) :
    2 ≤ (drive (multiLines n ms) root descend (fuel+1) c).seq.finish.reverse.length := by
  have pos : ¬ c.pos ≥ (multiLines n ms).size := by
    have := congrArg List.length rest
    rw [List.length_drop,Array.length_toList,List.length_cons] at this
    omega
  have line : root.current (multiLines n ms) c.pos = ⟨⟨l,0⟩,none⟩ := by
    change view #[] (multiLines n ms)[c.pos]! = _
    rw [current_line rest];rfl
  rw [drive,instruction,if_neg pos,line]
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (para n ms c.pos l short c.refs)
  simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,text_open l short,
    show root.path = #[] from rfl,e]
  exact monotone _ _ _ _ _ _ b one

private theorem second (n : Nat) (ms : List Nat) (descend : Input → Cursor → Cursor)
    (rs : List Nat) (fuel : Nat) (c : Cursor) (one : 1 ≤ c.seq.done.length)
    (enough : rs.length ≤ fuel)
    (rest : (multiLines n ms).toList.drop c.pos = rs.map ticks ++ [['x']]) :
    2 ≤ (drive (multiLines n ms) root descend (fuel+1) c).seq.finish.reverse.length := by
  induction rs generalizing c fuel with
  | nil => exact next_text n ms descend fuel c one ['x'] [] (.inr (.inr rfl)) rest
  | cons k rs ih =>
    by_cases short : Short (ticks k)
    · exact next_text n ms descend fuel c one _ (rs.map ticks ++ [['x']]) short rest
    have pos : ¬ c.pos ≥ (multiLines n ms).size := by
      have := congrArg List.length rest
      simp only [List.length_drop,Array.length_toList,List.length_append,List.length_map,
        List.length_cons,List.length_nil] at this
      omega
    have line : root.current (multiLines n ms) c.pos = ⟨fLine k,none⟩ := by
      change view #[] (multiLines n ms)[c.pos]! = _
      rw [current_line (xs := rs.map ticks ++ [['x']]) (u := ticks k) rest];rfl
    rw [drive,instruction,if_neg pos,line]
    by_cases hk : k = 0
    · subst k
      have tail : (multiLines n ms).toList.drop (c.pos+1) = rs.map ticks ++ [['x']] := by
        rw [← List.tail_drop,rest];rfl
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        let s := if c.seq.seen then { c.seq with gap := true } else c.seq
        have h : 1 ≤ s.done.length := by unfold s;split <;> exact one
        exact ih fuel ⟨s,c.pos+1,c.refs⟩ h (Nat.le_of_succ_le_succ enough) tail
    · have hn : 3 ≤ k := by
        have h1 : k ≠ 1 := fun e => short (e.symm ▸ (show Short (ticks 1) from .inl rfl))
        have h2 : k ≠ 2 := fun e => short (e.symm ▸ (show Short (ticks 2) from .inr (.inl rfl)))
        omega
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,fence_opens _ hn,emitLiteral]
      exact monotone _ _ _ _ _ _ _ one

private theorem at_least_two (n : Nat) (ms : List Nat) (hn : 3 ≤ n)
    (long : ¬ ∀ m ∈ ms, m < n) :
    2 ≤ (CM.parse (String.mk (source n ms))).length := by
  obtain ⟨c,step,one,rs,enough,rest⟩ := position n ms hn long
  let s := normalize (String.mk (source n ms))
  let out := run (splitSource s) root (s.length+1) (splitSource s).size (root.beginAt {})
  change 2 ≤ (out.seq.finish.reverse.map (resolveBlock (CM.inlines out.refs))).length
  rw [List.length_map]
  unfold out
  rw [show splitSource s = multiLines n ms from source_input n ms,line_count,run,drive,step]
  exact second n ms _ rs ms.length c one enough rest

/-- No payload inspection is needed. A finite-state test for a document
with exactly one code node suffices on the regular fence template. -/
theorem only_code_iff (n : Nat) (ms : List Nat) (hn : 3 ≤ n) :
    (∃ i s, (parse (String.mk (source n ms))).trees = [.code i s]) ↔ ∀ m ∈ ms, m < n := by
  constructor
  · rintro ⟨i,s,e⟩
    apply Classical.byContradiction
    intro long
    have two := at_least_two n ms hn long
    rw [← interpret_parse,interpret,List.length_map,e] at two
    contradiction
  · intro short
    obtain ⟨i,s,e⟩ := code n ms hn short
    exact ⟨i,s,by rw [e]⟩

end CM.Surface.FenceIG
