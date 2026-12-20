import CM.Sync.Choices

/-!
# Where the three-factor approximation determines the annotation

The empty source has just one synchronized word. Two tilde lines are
checked exactly. Everywhere else two independent role changes per scalar
preserve every factor, even with all packets fixed to the canonical data.
The multiplicity below counts different words for one source, irrespective
of how many derivations individual grammars have.
-/
namespace CM.Meet
open Sync Sync.Choices

def Good (xs : Chars) := xs = [] ∨ Choices.pair xs

/-- On the ordinary branch the canonical packet track already discharges
every test except the regular restriction on local roles. -/
theorem accepted_iff {w : Word} (ordinary : ¬twoRuns w)
    (fixed : Sync.payload w = Sync.payload (annotate (source w))) :
    Refined.accepts w ↔ Sync.roleTest.run w = true := by
  refine ⟨fun h => h.1.1.2,fun ok => ?_⟩
  have good : language (annotate (source w)) := ⟨_,rfl⟩
  have same := (source_eq (source w)).symm
  have t := (same_tree same fixed).mpr ((decompose _).mp good).2.2
  have g := transplant (Grammar.necessary _ good) same fixed ok
  obtain ⟨s,l,r⟩ := (Grammar.factors _).mp g
  exact ⟨⟨s,program_ok t⟩,.inr ⟨ordinary,l⟩,.inr ⟨ordinary,r⟩⟩

private def left (r : Role) : Role := if r = .plain then .codeText else .plain
private def right (r : Role) : Role := if r = .text then .codeText else .text

private theorem distinct (r : Role) : left r ≠ right r := by
  unfold left right
  split <;> split <;> simp_all

private def alternatives : Word → List Word
  | [] => [[]]
  | (c,r,p)::w =>
    let vs := alternatives w
    vs.map ((c,left r,p) :: ·) ++ vs.map ((c,right r,p) :: ·)

private theorem count (w : Word) : (alternatives w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [alternatives,ih,Nat.pow_succ,Nat.mul_two]

private theorem unique (w : Word) : (alternatives w).Nodup := by
  induction w with
  | nil => simp [alternatives]
  | cons a w ih =>
    obtain ⟨c,r,p⟩ := a
    rw [alternatives,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · exact ih.imp (fun ne eq => ne (List.cons.inj eq).2)
    · exact ih.imp (fun ne eq => ne (List.cons.inj eq).2)
    · intro x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact fun eq => distinct r (congrArg (fun a : Letter => a.2.1) (List.cons.inj eq).1)

private theorem properties (v w : Word) (h : v ∈ alternatives w) :
    source v = source w ∧ Sync.payload v = Sync.payload w ∧ Sync.roleTest.run v = true ∧
      (w ≠ [] → v ≠ w) := by
  induction w generalizing v with
  | nil =>
    have : v = [] := by simpa [alternatives] using h
    subst v
    exact ⟨rfl,rfl,rfl,fun ne => False.elim (ne rfl)⟩
  | cons a w ih =>
    obtain ⟨c,r,p⟩ := a
    have step (s : Role) (ok : Role.allowed c s = true) (diff : s ≠ r)
        (u : Word) (mem : u ∈ alternatives w) :
        source ((c,s,p)::u) = source ((c,r,p)::w) ∧
        Sync.payload ((c,s,p)::u) = Sync.payload ((c,r,p)::w) ∧
        Sync.roleTest.run ((c,s,p)::u) = true ∧
        ((c,r,p)::w ≠ [] → (c,s,p)::u ≠ (c,r,p)::w) := by
      obtain ⟨src,data,test,_⟩ := ih u mem
      refine ⟨congrArg (c :: ·) src,congrArg (p :: ·) data,?_,?_⟩
      · change (Role.allowed c s && Sync.roleTest.run u) = true
        rw [ok,test]; rfl
      · exact fun _ eq => diff (congrArg (fun a : Letter => a.2.1) (List.cons.inj eq).1)
    simp only [alternatives,List.mem_append,List.mem_map] at h
    rcases h with ⟨u,m,rfl⟩|⟨u,m,rfl⟩
    · apply step _ _ _ u m
      · unfold left; split <;> rfl
      · unfold left; split <;> simp_all [ne_comm]
    · apply step _ _ _ u m
      · unfold right; split <;> rfl
      · unfold right; split <;> simp_all [ne_comm]

/-- At least 2^n distinct spurious words for each nonempty source outside
the special branch. All of them retain the full canonical payload. -/
theorem exponential (xs : Chars) (h : ¬Good xs) :
    ∃ ws : List Word, ws.Nodup ∧ ws.length = 2 ^ xs.length ∧
      ∀ w ∈ ws, source w = xs ∧ Refined.accepts w ∧
        Sync.payload w = Sync.payload (annotate xs) ∧ ¬ language w := by
  refine ⟨alternatives (annotate xs),unique _,by rw [count,length_eq],?_⟩
  intro w hw
  obtain ⟨src,data,test,diff⟩ := properties w (annotate xs) hw
  rw [source_eq] at src
  have outside : ¬twoRuns w := by
    rw [twoRuns,src]
    exact fun p => h (.inr p)
  refine ⟨src,(accepted_iff outside (by rw [src]; exact data)).mpr test,data,?_⟩
  rw [canonical,src]
  apply diff
  exact fun e => h (.inl ((source_eq xs).symm.trans (congrArg source e)))

theorem ambiguity (xs : Chars) (h : ¬Good xs) :
    ∃ w, source w = xs ∧ Refined.accepts w ∧ Sync.payload w = Sync.payload (annotate xs) ∧ ¬ language w := by
  obtain ⟨ws,_,n,all⟩ := exponential xs h
  obtain ⟨w,mem⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < ws.length by rw [n]; exact Nat.two_pow_pos _)
  exact ⟨w,all w mem⟩

theorem exact_fiber (xs : Chars) :
    (∀ w, source w = xs → Refined.accepts w → language w) ↔ Good xs := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro h
    obtain ⟨w,s,a,_,bad⟩ := ambiguity xs h
    exact bad (all w s a)
  · rintro (rfl|pair) w s a
    · have : w = [] := by simpa [source] using s
      subst w
      exact ⟨[],rfl⟩
    · exact (Refined.exact_on_runs (show twoRuns w by rw [twoRuns,s]; exact pair)).mp a

theorem gap (k : Nat) :
    ∃ w, (source w).length = k+1 ∧ Refined.accepts w ∧ ¬ language w := by
  have outside : ¬Good (List.replicate (k+1) 'x') := by
    rintro (empty|⟨n,m,hn,hm,e⟩)
    · simp [List.replicate_succ] at empty
    · cases n with
      | zero => contradiction
      | succ n => simp [List.replicate_succ,ticks] at e
  obtain ⟨w,s,a,_,bad⟩ := ambiguity _ outside
  exact ⟨w,by rw [s,List.length_replicate],a,bad⟩

end CM.Meet
