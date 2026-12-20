import CM.Sync.Choices.Pair
import CM.Sync.Boundary

/-!
# Exact ownership requires more than a finite-state role test

Give all second-line tildes the closing role. Two suffix widths must
lead to the same state of a finite right-to-left scan. Use the larger
width for the common opening run. The shorter suffix should now be
rejected and the longer one accepted, although the scan cannot tell
them apart. All packet data are fixed throughout.
-/
namespace CM.Sync.Choices

private theorem collision {Q : Type} (qs : List Q)
    (f : Nat → Q) (inside : ∀ i, f i ∈ qs) : ∃ i j, i < j ∧ f i = f j := by
  induction qs generalizing f with
  | nil => have bad := inside 0; contradiction
  | cons q qs ih =>
    by_cases seen : ∃ i, f i = q
    · obtain ⟨i,e⟩ := seen
      by_cases again : ∃ j, i < j ∧ f j = q
      · obtain ⟨j,lt,eq⟩ := again
        exact ⟨i,j,lt,e.trans eq.symm⟩
      · have rest (k) : f (i+1+k) ∈ qs :=
          (List.mem_cons.mp (inside _)).resolve_left
            (fun eq => again ⟨i+1+k,by omega,eq⟩)
        obtain ⟨a,b,lt,eq⟩ := ih (fun k => f (i+1+k)) rest
        exact ⟨i+1+a,i+1+b,by omega,eq⟩
    · exact ih f (fun i => (List.mem_cons.mp (inside i)).resolve_left
        (fun eq => seen ⟨i,eq⟩))

private def first (n : Nat) : Word :=
  List.replicate n ('~',Role.fenceOpen,default) ++ [('\n',Role.codeBlock,default)]

private def last (m : Nat) : Word :=
  List.replicate m ('~',Role.fenceClose,default)

private theorem spelling (n m : Nat) :
    source (first n ++ last m) = ticks n ++ ['\n'] ++ ticks m := by
  simp [source,first,last,ticks,List.map_replicate]

private theorem closing (n m : Nat) (hm : 0 < m) :
    (roleTest (if n ≤ m then Role.fenceClose else Role.codeBlock)).run
      (first n ++ last m) = true ↔ n ≤ m := by
  rw [role_iff _ _ _ _ (spelling n m)]
  have roles : tags (first n ++ last m) =
      List.replicate n Role.fenceOpen ++ [.codeBlock] ++ List.replicate m .fenceClose := by
    simp [tags,first,last,List.map_replicate]
  rw [roles,List.append_cancel_left_eq]
  cases m with
  | zero => contradiction
  | succ m => by_cases e : n ≤ m+1 <;> simp [e,List.replicate_succ]

theorem ownership_not_regular_of
    (h : ∀ (w : Word) (n m : Nat), 3 ≤ n → 0 < m →
      source w = ticks n ++ ['\n'] ++ ticks m →
      (ownership w ↔
        (roleTest (if n ≤ m then Role.fenceClose else Role.codeBlock)).run w = true)) :
    ¬ ∃ p : IG.Probe Letter Bool, ∀ w, pair (source w) → (p.run w = true ↔ ownership w) := by
  rintro ⟨p,test⟩
  have accepts (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) :
      p.run (first n ++ last m) = true ↔ n ≤ m :=
    (test _ ⟨n,m,hn,hm,spelling n m⟩).trans
      ((h _ n m hn hm (spelling n m)).trans (closing n m hm))
  obtain ⟨Q,d,out,run⟩ := p.finite
  obtain ⟨i,j,lt,eq⟩ := collision d.states (fun k => d.run (last (k+3))) (fun _ => d.all _)
  have same (xs : Word) : p.run (xs ++ last (i+3)) = p.run (xs ++ last (j+3)) := by
    rw [← run,← run]
    simp only [IG.Look.DFA.run,List.foldr_append] at eq ⊢
    rw [eq]
  have no := (accepts (j+3) (i+3) (by omega) (by omega)).mp
  have yes := (accepts (j+3) (j+3) (by omega) (by omega)).mpr (Nat.le_refl _)
  exact Nat.not_le_of_gt (show i+3 < j+3 by omega) (no ((same _).trans yes))

end CM.Sync.Choices
