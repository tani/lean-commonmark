import CM.Sync.TreeWeight
import CM.Surface.MachineBlock
import CM.Surface.MachineScan

/-! Every accepted stack/counter program admits an independent syntax
stream with at most six symbols per source character. Neither the number
of instructions nor the stack and counter heights are bounded. -/
namespace CM.Sync.TreeCodec

open Surface.Machine InlineGrammar Weight

private theorem paid (op : Op) (w : List Op) (xs added : Stack) (t : State)
    (step : stack added ≤ 4 * (token op).length)
    (tail : stack t.items ≤ stack (added ++ xs) + 4 * (spelling w).length + 1) :
    stack t.items ≤ stack xs + 4 * (token op ++ spelling w).length + 1 := by
  have split : stack (added ++ xs) = stack added + stack xs := by
    clear step tail
    induction added with
    | nil => simp
    | cons x ys ih => simp [ih,Nat.add_assoc]
  rw [split] at tail
  rw [List.length_append]
  omega

private theorem scan_size (w : List Op) (bs : Brackets) (xs : Stack) (n : Nat)
    (ok : (runCounter bs.length w).isSome = true) :
    ∃ t, Derives (atPos bs xs n (spelling w)) t ∧
      stack t.items ≤ stack xs + 4 * (spelling w).length + 1 := by
  induction w generalizing bs xs n with
  | nil =>
    refine ⟨atPos bs (lit "z" :: xs) (n+1) [] 'z',.step (first_iff.mpr rfl) (.done rfl),?_⟩
    change 5 + stack xs ≤ stack xs + 4 * 1 + 1
    omega
  | cons op w ih =>
    rw [show spelling (op :: w) = token op ++ spelling w by simp [spelling]]
    cases op with
    | push c =>
      let added := [lit ".",lit "a",.run (opener c)]
      obtain ⟨t,h,q⟩ := ih bs (added ++ xs) (n+3) ok
      exact ⟨t,opening _ _ _ _ c h,paid _ _ xs added t (by cases c <;> decide) q⟩
    | pop c =>
      let added := [lit ".",.run (closer c),lit "a"]
      obtain ⟨t,h,q⟩ := ih bs (added ++ xs) (n+3) ok
      exact ⟨t,closing _ _ _ _ c h,paid _ _ xs added t (by cases c <;> decide) q⟩
    | inc =>
      let added := [lit ".",lit "["]
      let next := (token .inc ++ spelling w,n) :: bs
      obtain ⟨t,h,q⟩ := ih next (added ++ xs) (n+2) ok
      refine ⟨t,?_,paid _ _ xs added t (by decide) q⟩
      exact .step (first_iff.mpr rfl)
        (escape next (lit "[" :: xs) (n+1) (spelling w) '[' h)
    | dec =>
      let added := [lit ".",lit "]"]
      obtain ⟨t,h,q⟩ := ih bs.tail (added ++ xs) (n+2)
        (by simpa only [List.length_tail,runCounter] using ok)
      exact ⟨t,decrement _ _ _ _ h,paid _ _ xs added t (by decide) q⟩
    | zero =>
      cases bs with
      | nil =>
        let added := [lit ".",lit "](p)"]
        obtain ⟨t,h,q⟩ := ih [] (added ++ xs) (n+2) ok
        refine ⟨t,?_,paid _ _ xs added t (by decide) q⟩
        exact .step (first_iff.mpr rfl)
          (escape [] (lit "](p)" :: xs) (n+1) (spelling w) ')' h)
      | cons => simp [runCounter] at ok

theorem short_machine (w : List Op) (ok : Valid w) :
    (encode (Surface.parse (String.mk (program w)))).length ≤ 6 * (program w).length := by
  rw [Weight.paragraph _ (blocks_program w) ((safe_iff w).mpr ok)]
  obtain ⟨t,h,q⟩ := scan_size w [] [lit "."] 1 ok.2
  have e : CM.inlines {} (String.mk (program w)) = resolve t.items :=
    inlines_iff.mpr ⟨t,escape [] [] 0 (spelling w) '\n' h,rfl⟩
  rw [e]
  have := resolve_le t.items
  rw [show stack [lit "."] = 5 from rfl] at q
  simp only [program,spelling,List.length_append,List.length_cons,List.length_nil] at *
  omega

end CM.Sync.TreeCodec
