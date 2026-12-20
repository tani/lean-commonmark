import CM.Sync.Role
import CM.Sync.Choices.FenceSpans

/-!
# Character roles for two physical tilde lines

The block dispatcher consumes both lines in either case. The local sweep
assigns closing marks exactly when the run on the second line is long
enough. The proof follows the actual backwards search for the last line
and the forwards sweep of the physical span.
-/
namespace CM.Sync.Choices
open BlockGrammar

private def pair (n m : Nat) : Chars := ticks n ++ ['\n'] ++ ticks m

private theorem pair_length (n m : Nat) : (pair n m).length = n+1+m := by
  simp [pair,ticks]; omega

private theorem final_tick (n m i : Nat) (h : i < m) :
    (pair n m).toArray[n+1+i]? = some '~' := by
  unfold pair
  rw [List.getElem?_toArray,List.getElem?_append_right (by simp [ticks])]
  simp [ticks,List.getElem?_replicate]; omega

private theorem at_lf (n m : Nat) : (pair n m).toArray[n]? = some '\n' := by
  unfold pair
  rw [List.getElem?_toArray,List.getElem?_append_left (by simp [ticks]),
    List.getElem?_append_right (by simp [ticks])]
  simp [ticks]

private theorem at_char {a : Array Char} {i : Nat} {c : Char} (h : a[i]? = some c) :
    a[i]! = c := by
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi]
    rw [Array.getElem?_eq_getElem hi,Option.some.injEq] at h
    exact h
  · simp [Array.getElem?_eq_none (Nat.le_of_not_gt hi)] at h

private def previous (a : Array Char) (_ j : Nat) : Id (ForInStep Nat) :=
  if Role.eol a[j-1]! then .done j else .yield (j-1)

private theorem rewind (n m k : Nat) (hk : k ≤ m) (is : List Nat) (fuel : k < is.length) :
    forIn is (n+1+k) (previous (pair n m).toArray) = (pure (n+1) : Id Nat) := by
  induction k generalizing is with
  | zero =>
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [List.forIn_cons]
      simp only [previous,Nat.add_zero,Nat.add_sub_cancel,at_char (at_lf n m)]
      rfl
  | succ k ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [List.forIn_cons]
      simp only [previous,show n+1+(k+1)-1 = n+1+k by omega,at_char (final_tick n m k hk)]
      exact ih (by omega) is (by simpa using fuel)

private theorem last_line (n m : Nat) (hm : 0 < m) :
    Role.lastLine (pair n m).toArray 0 (n+1+m) = (n+1,n+1+m) := by
  have endMark : (pair n m).toArray[n+1+m-1]? = some '~' := by
    rw [Nat.add_sub_assoc hm]
    exact final_tick _ _ _ (by omega)
  have nl : (some '~' == some '\n') = false := by decide
  have cr : (some '~' == some '\r') = false := by decide
  simp only [Role.lastLine,List.size_toArray,pair_length,Nat.min_self,endMark,nl,cr,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,Id.bind_eq,Id.pure_eq,
    Std.Range.forIn_eq_forIn_range',Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  change (forIn (List.range' 0 (n+1+m) 1) (n+1+m) (previous (pair n m).toArray),n+1+m) = _
  rw [rewind _ _ _ (Nat.le_refl _) _ (by simp)]
  rfl

private theorem first_line (n m : Nat) :
    (pair n m).takeWhile (fun c => !Role.eol c) = ticks n := by
  simp [pair,ticks,List.takeWhile_append,List.takeWhile_replicate,List.takeWhile_cons,
    Role.eol]

private theorem second_line (n m : Nat) :
    ((pair n m).toArray.extract (n+1) (n+1+m)).toList = ticks m := by
  rw [Array.toList_extract,List.toList_toArray,List.extract]
  have len : (ticks n ++ ['\n']).length = n+1 := by simp [ticks]
  unfold pair
  rw [← len,List.drop_left,List.take_of_length_le (by simp [ticks]; omega)]

private def markers (n m : Nat) : Role.FencePos :=
  ⟨0,n,n,if n ≤ m then n+1 else n+1+m⟩

private theorem locate (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) :
    Role.fencePos (pair n m).toArray (pair n m) 0 ⟨.codeBlock,0,(pair n m).length⟩ [] =
      some (markers n m) := by
  have line : ∀ k, Line.mk (ticks k) 0 = fLine k := fun _ => rfl
  have strip : ∀ k, (fLine k).strip 3 = fLine k := by intro k; cases k <;> rfl
  have viewed : view ([] : List Frame).reverse.toArray (ticks m) = ⟨fLine m,none⟩ := rfl
  simp only [Role.fencePos,first_line,line,fence_opens n hn,strip,
    pair_length,last_line n m hm,second_line,viewed,fence_closes]
  simp [markers,fLine,fHeader,ticks]

private theorem run_roles (n i : Nat) (f : Role.FencePos) (r : Role)
    (h : ∀ j, i ≤ j → j < i+n → f.atScalar '~' j = r) :
    ((ticks n).zipIdx i).map (fun p => f.atScalar p.1 p.2) = List.replicate n r := by
  have len : ((ticks n).zipIdx i).length = n := by simp [ticks]
  refine Eq.trans ?_ (congrArg (fun k => List.replicate k r) len)
  apply List.map_eq_replicate_iff.mpr
  rintro ⟨c,j⟩ mem
  obtain ⟨lo,hi,e⟩ := List.mem_zipIdx mem
  simp [ticks] at hi e
  exact e.symm ▸ h j lo hi

private theorem marked (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) (d : Surface.Document) :
    roles (String.mk (pair n m)) d =
      List.replicate n Role.fenceOpen ++ [.codeBlock] ++
        List.replicate m (if n ≤ m then .fenceClose else .codeBlock) := by
  have opening : ((ticks n).zipIdx 0).map (fun p => (markers n m).atScalar p.1 p.2) =
      List.replicate n .fenceOpen := by
    apply run_roles
    intro j _ hi
    simp only [Nat.zero_add] at hi
    simp [markers,Role.FencePos.atScalar,hi]
  have closing : ((ticks m).zipIdx (n+1)).map (fun p => (markers n m).atScalar p.1 p.2) =
      List.replicate m (if n ≤ m then .fenceClose else .codeBlock) := by
    apply run_roles
    intro j lo hi
    by_cases h : n ≤ m
    · simp [markers,Role.FencePos.atScalar,h,show ¬j<n by omega,lo]
    · simp [markers,Role.FencePos.atScalar,h,show ¬j<n by omega,hi]
  have spans : Surface.positions (String.mk (pair n m)) d =
      ([],[⟨.codeBlock,0,(pair n m).length⟩]) := by
    rw [pair_length]
    exact fence_positions n m hn hm d
  rw [roles,spans,show (String.mk (pair n m)).toList = pair n m from rfl,
    Role.project_fence _ _ (locate n m hn hm)]
  unfold pair
  simp only [List.zipIdx_append,List.map_append,opening,
    show (ticks n).length = n by simp [ticks],
    show (ticks n ++ ['\n']).length = n+1 by simp [ticks],Nat.zero_add,closing]
  simp [markers,Role.FencePos.atScalar]

theorem fence_roles (n m : Nat) (hn : 3 ≤ n) (hm : n ≤ m) (d : Surface.Document) :
    roles (String.mk (ticks n ++ ['\n'] ++ ticks m)) d =
      List.replicate n Role.fenceOpen ++ [.codeBlock] ++ List.replicate m .fenceClose := by
  simpa only [if_pos hm] using marked n m hn (by omega) d

theorem fence_roles_short (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) (hlt : m < n)
    (d : Surface.Document) :
    roles (String.mk (ticks n ++ ['\n'] ++ ticks m)) d =
      List.replicate n Role.fenceOpen ++ [.codeBlock] ++ List.replicate m .codeBlock := by
  simpa only [if_neg (Nat.not_le.mpr hlt)] using marked n m hn hm d

end CM.Sync.Choices
