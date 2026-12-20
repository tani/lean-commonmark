import CM.Ext.Refs
import CM.Ext.Look

/-!
# Bounded lookahead for CommonMark reference labels

The normalization algorithm can inspect a whole spelling. A label succeeds
or fails, returns its normalized key and determines its consumed prefix
using only the first 1001 source characters. The scanner may look past
that bound on failures. The proof concerns its result.
-/
namespace CM.ExtRefs.Labels

private theorem body_step (c d : Char) (xs : Chars) :
    Lex.labelBody.run (c :: d :: xs) =
    if c = '\\' ∧ asciiPunct d then
      PEG.addCount 2 (Lex.labelBody.run xs)
    else if "[]".contains c then some (0,c :: d :: xs)
    else PEG.addCount 1 (Lex.labelBody.run (d :: xs)) := by
  let atom := PEG.alt Lex.escaped (PEG.except (PEG.oneOf "[]"))
  have one : atom.run (c :: d :: xs) =
      if c = '\\' ∧ asciiPunct d then some (2,xs)
      else if "[]".contains c then none else some (1,d :: xs) := by
    by_cases hc : c = '\\' <;> cases hd : asciiPunct d <;> cases hb : "[]".contains c <;>
      try subst c
    all_goals
      simp [atom,Lex.escaped,PEG.except,PEG.oneOf,PEG.run,PEG.ch,PEG.chain,PEG.any,
        *] <;> rfl
  change (PEG.star atom).run _ = _
  rw [PEG.star_unfold, one]
  by_cases he : c = '\\' ∧ asciiPunct d
  · rw [if_pos he,if_pos he]; rfl
  · rw [if_neg he,if_neg he]
    by_cases e : "[]".contains c <;> simp only [e] <;> rfl

private theorem body_end (rest : Chars) :
    Lex.labelBody.run (']' :: rest) = some (0,']' :: rest) := by
  change (PEG.star _).run _ = _
  rw [PEG.star_unfold]
  have e : "[]".contains ']' = true := by
    simp (config := { decide := true }) [String.contains,String.any,String.anyAux]
  simp [Lex.escaped,PEG.except,PEG.oneOf,PEG.run,PEG.ch,PEG.chain,e]

private theorem body_suffix (w rest other : Chars)
    (h : Lex.labelBody.run (w ++ ']' :: rest) = some (w.length, ']' :: rest)) :
    Lex.labelBody.run (w ++ ']' :: other) = some (w.length, ']' :: other) := by
  cases w with
  | nil => exact body_end other
  | cons c cs =>
    cases cs with
    | nil =>
      simp only [List.cons_append,List.nil_append,body_step,body_end,
        List.length_cons,List.length_nil] at h ⊢
      split at h
      · simp [PEG.addCount] at h
        obtain ⟨_,_,bad⟩ := h
        omega
      · rename_i e
        simp only [if_neg e]
        split at h <;> simp_all [PEG.addCount]
    | cons d cs =>
      simp only [List.cons_append,body_step,List.length_cons] at h ⊢
      split at h
      · rename_i e
        simp only [if_pos e]
        simp [PEG.addCount] at h
        obtain ⟨n,h,hn⟩ := h
        have : n = cs.length := by omega
        subst n
        rw [body_suffix cs rest other h]
        simp [PEG.addCount,Nat.add_comm]; omega
      · rename_i e
        simp only [if_neg e]
        split at h
        · simp at h
        · rename_i f
          simp only [if_neg f]
          simp [PEG.addCount] at h
          obtain ⟨n,h,hn⟩ := h
          have : n = cs.length + 1 := by omega
          subst n
          have ih := body_suffix (d :: cs) rest other h
          simp only [List.cons_append,List.length_cons] at ih
          rw [ih]
          simp [PEG.addCount, Nat.add_comm]
termination_by w.length
decreasing_by all_goals simp_all only [List.length_cons]; omega

/-- Once the closing bracket has been recognized, any continuation gives
the same decision, key and consumed length. -/
theorem stable {xs rest : Chars} {k : String} (h : label xs = some (k,rest)) :
    ∃ u : Chars, xs = u ++ rest ∧ u.length ≤ 1001 ∧ ∀ z, label (u ++ z) = some (k,z) := by
  obtain ⟨w,rfl,len,body,eq,ne⟩ := label_iff.mp h
  refine ⟨'[' :: (w ++ [']']),by simp,?_,fun z => label_iff.mpr ?_⟩
  · simp; omega
  · exact ⟨w,by simp,len,PEG.judges_iff.mpr (body_suffix w rest z body.sound),eq,ne⟩

theorem append {xs rest : Chars} {k : String} (h : label xs = some (k,rest)) (z : Chars) :
    label (xs ++ z) = some (k,rest ++ z) := by
  obtain ⟨u,rfl,_,ok⟩ := stable h
  rw [List.append_assoc]
  exact ok _

theorem label_take (xs : Chars) :
    label xs = (label (xs.take 1001)).map (fun r => (r.1,r.2 ++ xs.drop 1001)) := by
  cases h : label xs with
  | none =>
    cases e : label (xs.take 1001) with
    | none => rfl
    | some r =>
      obtain ⟨k,rest⟩ := r
      have bad := append e (xs.drop 1001)
      rw [List.take_append_drop,h] at bad
      contradiction
  | some r =>
    obtain ⟨k,rest⟩ := r
    obtain ⟨u,rfl,len,ok⟩ := stable h
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le len
    rw [e,List.take_append,ok,List.drop_append]
    simp

/-- A successful observation includes both the key and the number of
characters consumed, including the brackets. -/
abbrev Answer := Option (Key × Fin 1002)

private theorem count_lt {xs rest : Chars} {k : String}
    (h : label xs = some (k,rest)) : xs.length - rest.length < 1002 := by
  obtain ⟨u,rfl,len,_⟩ := stable h
  rw [List.length_append]
  omega

def answer (xs : Chars) : Answer :=
  match h : label xs with
  | none => none
  | some (k,rest) => some (⟨k,label_key h⟩,⟨xs.length - rest.length,count_lt h⟩)

theorem answer_take (xs : Chars) : answer (xs.take 1001) = answer xs := by
  unfold answer
  split <;> rename_i e <;> split <;> rename_i h <;>
    rw [label_take xs,e] at h
  · contradiction
  · contradiction
  · cases h
    simp only [Option.some.injEq,Prod.mk.injEq,true_and]
    apply Fin.ext
    simp only [List.length_append,List.length_take,List.length_drop]
    omega

theorem recover (xs : Chars) :
    (answer xs).map (fun r => (r.1,xs.drop r.2.val)) = readLabel xs := by
  unfold answer
  split
  · rename_i e
    exact (readLabel_none e).symm
  · rename_i k tail h
    rw [readLabel_some h]
    obtain ⟨u,rfl,_,_⟩ := stable h
    simp

/-- Evaluate on the bounded window without counting the unread suffix. -/
def peek (xs : Chars) : Answer := answer (xs.take 1001)

theorem peek_exact (xs : Chars) :
    (peek xs).map (fun r => (r.1.val,xs.drop r.2.val)) = label xs := by
  rw [peek,answer_take]
  have := congrArg (Option.map fun r => (r.1.val,r.2)) (recover xs)
  simp only [Option.map_map, Function.comp_def] at this
  rw [this]
  unfold readLabel
  split <;> rename_i h <;> exact h.symm

abbrev Window := {xs : Chars // xs.length ≤ 1001}

noncomputable def windows : List Window :=
  (spellings 1001).pmap (fun xs (h : xs.length ≤ 1001) => (⟨xs,h⟩ : Window))
    (fun _ h => (spellings_iff _ _).mp h)

noncomputable def machine : IG.Look.DFA Window Char where
  states := windows
  all x := List.mem_pmap.mpr ⟨x.val,(spellings_iff _ _).mpr x.property,rfl⟩
  step c s := ⟨(c :: s.val).take 1001,by simp; omega⟩
  eof := ⟨[],by simp⟩

theorem run (xs : Chars) : (machine.run xs).val = xs.take 1001 := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change (c :: (machine.run xs).val).take 1001 = _
    rw [ih,List.take_succ_cons,List.take_take]
    rfl

variable {N F : Type}

/-- Filter an arbitrary character IG by the exact normalized label and
its width at the start of the input. The same machine can guard any
production using `IG.Look.compile`. -/
noncomputable def compile (g : IG.Grammar N F Char) (accept : Answer → Bool) :
    IG.Grammar (IG.Look.Tag N Window) F Char :=
  IG.Look.intersect g machine (fun s => accept (answer s.val))

theorem compile_iff (g : IG.Grammar N F Char) (accept : Answer → Bool) (xs : Chars) :
    (compile g accept).Generates xs ↔ g.Generates xs ∧ accept (answer xs) = true := by
  rw [compile,IG.Look.intersect_iff,run,answer_take]

end CM.ExtRefs.Labels
