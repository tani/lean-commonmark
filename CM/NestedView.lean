import CM.NestedOpen
import CM.NestedInput
import CM.NestedRows
import CM.NestedStable

/-!
The nested witness passes through the full parser. The induction follows
one extra list item at a time. It is independent of the final reference
environment, later siblings, and whether a pending list is later loosened.
-/
namespace CM.Nested
open BlockGrammar

private theorem initial (n : Nat) (ms : List Nat) (j : Nat) (input : Input)
    (hi : input.idx = 0) (hp : input.path = path n)
    (hv : input.current (lines n ms j) 0 = ⟨lineAt n 0,none⟩) :
    ∃ c, instruction (lines n ms j) input (input.beginAt {}) = .advance c ∧
      c.seq.done.reverse.head? = some (.code (fHeader 3).info (text n ms j)) := by
  have pos : ¬ (0 ≥ ms.length + 2) := by omega
  simp only [instruction, Input.beginAt, hi, length_lines, pos, ↓reduceIte, hv, openFence]
  let s := lines n ms j
  change ∃ c, emitLiteral (.fence (fHeader 3)) s input.path (lineAt n 0) ⟨{},0,{}⟩ = .advance c ∧ _
  have lit : (literal (.fence (fHeader 3)) s (path n) 0 (lineAt n 0)).1 =
      .code (fHeader 3).info (text n ms j) := by
    unfold literal s
    rw [length_lines]
    rfl
  rw [hp]
  unfold emitLiteral
  exact ⟨_,rfl,congrArg some lit⟩

private theorem along (n : Nat) (ms : List Nat) (j : Nat) (refs : Refs)
    (r d fuel : Nat) (input : Input) (hh : d+r=n) (hf : r ≤ fuel)
    (hi : input.idx = 0) (hp : input.path = path d)
    (hv : input.current (lines n ms j) 0 = ⟨lineAt d r,none⟩) :
    FirstCode ((run (lines n ms j) input (fuel+1) (lines n ms j).size
      (input.beginAt {})).seq.finish.reverse.map (resolveBlock (inlines refs))) (text n ms j) := by
  induction r generalizing d input fuel with
  | zero =>
    rw [Nat.add_zero] at hh
    subst d
    obtain ⟨next, step, saved⟩ := initial n ms j input hi hp hv
    rw [run,length_lines,drive,step]
    have hd := stable (lines n ms j) input
      (fun ch => run (lines n ms j) ch fuel ((lines n ms j).size - ch.idx))
      (ms.length+1) next _ saved
    rw [length_lines] at hd
    obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp hd
    rw [eq,List.map_cons,resolveBlock]
    exact .found
  | succ r ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have st := first_step n d r ms j input hi hp hv
      rw [run,length_lines,drive,st]
      apply item_stable
      have smaller := ih (d+1) fuel (child d r) (by omega) (by omega) rfl rfl rfl
      rw [length_lines] at smaller
      exact smaller

theorem first_code (n : Nat) (ms : List Nat) (j : Nat) :
    FirstCode (CM.parse (String.mk (source n ms j))) (text n ms j) := by
  let s := normalize (String.mk (source n ms j))
  have eq : splitSource s = lines n ms j := source_input n ms j
  let result := run (splitSource s) root (s.length+1) (splitSource s).size (root.beginAt {})
  change FirstCode (result.seq.finish.reverse.map (resolveBlock (inlines result.refs))) _
  unfold result
  rw [eq]
  apply along n ms j _ n 0 s.length root (by omega) (depth n ms j) rfl rfl
  have hd : (lines n ms j)[0]! = header n := by
    rw [getElem!_pos _ _ (by rw [length_lines]; omega)]
    simp [lines]
  change view #[] (lines n ms j)[0]! = _
  rw [hd]
  rfl

theorem FirstCode.unique {ts : Document} {a b : String}
    (x : FirstCode ts a) (y : FirstCode ts b) : a = b := by
  induction x with
  | found => cases y; rfl
  | down _ ih => cases y with | down z => exact ih z

theorem query_iff (n : Nat) (ms : List Nat) (j : Nat) :
    Query (source n ms j) ↔ (∀ m ∈ ms, m = 2*n) ∧ j = 2*n := by
  rw [← clean_iff]
  constructor
  · rintro ⟨s,h,ok⟩
    exact h.unique (first_code n ms j) ▸ ok
  · exact fun h => ⟨_,first_code n ms j,h⟩

theorem raw_query (w : Chars) : Raw w ↔ Query w ∧ Shape w := by
  constructor
  · rintro ⟨n,k,rfl⟩
    exact ⟨(query_iff _ _ _).mpr (by simp [List.mem_replicate]),n,_,_,rfl⟩
  · rintro ⟨h,n,ms,j,rfl⟩
    obtain ⟨ok,rfl⟩ := (query_iff n ms j).mp h
    have eq : ms = List.replicate ms.length (2*n) := by
      clear h
      induction ms with
      | nil => rfl
      | cons x xs ih =>
        rw [List.length_cons,List.replicate_succ]
        have tail := ih (fun a ha => ok a (by simp [ha]))
        rw [ok x (by simp)]
        exact congrArg (List.cons (2*n)) tail
    exact ⟨n,ms.length,congrArg (fun xs => source n xs (2*n)) eq⟩

end CM.Nested
