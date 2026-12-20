import CM.Sync.Choices.Pair
import CM.Sync.Choices.FenceTree
import CM.Sync.Choices.Compare
import CM.Sync.Choices.Fields
import CM.Sync.Choices.Count
import CM.Sync.Boundary

/-!
# An exact check of the chosen syntax tree on the two-run domain

The two factors inspect the same word. The first checks the raw widths,
selects the syntax format and checks the complete fields. When the body
has unbounded length, the second compares the number of tilde glyphs to
the width of the second raw line. No agreement of packet boundaries
with line or node boundaries is assumed.
-/
namespace CM.Sync.Choices
open IG

def twoRuns (w : Word) := pair (source w)
def closeRun (w : Word) := closed (source w)
def shortRun (w : Word) := shorter (source w)

theorem close_indexed : Indexed closeRun := closed_indexed.preimage alphabet Prod.fst
theorem short_indexed : Indexed shortRun := shorter_indexed.preimage alphabet Prod.fst

theorem case_iff (w : Word) : twoRuns w ↔ closeRun w ∨ shortRun w := by
  constructor
  · rintro ⟨n,m,hn,hm,e⟩
    rcases (show n ≤ m ∨ m < n by omega) with h|h
    · exact .inl ⟨n,m,hn,h,e⟩
    · exact .inr ⟨n,m,hn,hm,h,e⟩
  · rintro (⟨n,m,hn,h,e⟩|⟨n,m,hn,hm,_,e⟩)
    · exact ⟨n,m,hn,by omega,e⟩
    · exact ⟨n,m,hn,hm,e⟩

theorem disjoint {w : Word} (c : closeRun w) (s : shortRun w) : False := by
  obtain ⟨n,m,_,le,e⟩ := c
  obtain ⟨a,b,_,_,lt,f⟩ := s
  obtain ⟨rfl,rfl⟩ := widths (e.symm.trans f)
  omega

def equalCount (w : Word) : Prop :=
  (((w.dropWhile fun a => !(a.1 == '\n')).drop 1).map (fun _ => 1)).sum =
    (w.map glyphs).sum

theorem count_factor : Indexed equalCount :=
  suffix_count_indexed alphabet (fun a => a.1 == '\n') (fun _ => 1) glyphs

private theorem after (w : Word) (n m : Nat) (h : source w = ticks n ++ ['\n'] ++ ticks m) :
    ((w.dropWhile (fun a => !(a.1 == '\n'))).drop 1).length = m := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [source,ticks] at h
    | cons a w =>
      simp only [source,List.map_cons,ticks,List.replicate_zero,List.nil_append,
        List.cons_append,List.cons.injEq] at h
      have e := congrArg List.length h.2
      simpa [List.dropWhile_cons,h.1] using e
  | succ n ih =>
    cases w with
    | nil => simp [source,ticks] at h
    | cons a w =>
      simp only [source,List.map_cons,ticks,List.replicate_succ,List.cons_append,
        List.cons.injEq] at h
      simpa [List.dropWhile_cons,h.1] using ih w h.2

theorem count_iff (w : Word) (n m : Nat) (h : source w = ticks n ++ ['\n'] ++ ticks m) :
    equalCount w ↔ (w.map glyphs).sum = m := by
  have ones (xs : Word) : (xs.map (fun _ => 1)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih,Nat.add_comm]
  rw [equalCount,ones,after w n m h,eq_comm]

theorem pair_packed {xs : Chars} (h : pair xs) : Packed xs := by
  obtain ⟨n,m,hn,hm,rfl⟩ := h
  unfold Packed Fits
  rw [fence_parse_eq n m hn hm,TreeCodec.code_length]
  split <;> simp [ticks] <;> omega

theorem choice_direct {w : Word} (h : Packed (source w)) :
    treeChoice w ↔ direct w = some (Surface.parse (String.mk (source w))) := by
  unfold Packed Fits at h
  have k : (TreeCodec.encode (Surface.parse (String.mk (source w)))).length ≤
      32 * (payload w).length := by simpa only [source,payload,List.length_map] using h
  rw [treeChoice,represents,if_pos k]
  rfl

/-- Both positive and negative widths use an actual tree field recognizer. -/
def format (w : Word) : Prop :=
  (closeRun w ∧ emptyTest.run w = true) ∨ (shortRun w ∧ bodyTest.run w = true)

def lengthTest (w : Word) : Prop := closeRun w ∨ equalCount w

theorem format_indexed : Indexed format :=
  (close_indexed.filter emptyTest).union (short_indexed.filter bodyTest)

theorem length_indexed : Indexed lengthTest := close_indexed.union count_factor

theorem tree_iff (w : Word) :
    twoRuns w ∧ treeChoice w ↔ format w ∧ lengthTest w := by
  by_cases h : twoRuns w
  · rw [and_iff_right h,choice_direct (pair_packed h)]
    rcases (case_iff w).mp h with c|s
    · have no : ¬shortRun w := disjoint c
      simp only [format,lengthTest,c,no,true_and,false_and,or_false,true_or,and_true]
      obtain ⟨n,m,hn,hm,e⟩ := c
      rw [e,fence_parse n m hn hm,empty_iff]
    · have no : ¬closeRun w := fun c => disjoint c s
      simp only [format,lengthTest,s,no,false_and,true_and,false_or]
      obtain ⟨n,m,hn,hm,lt,e⟩ := s
      rw [e,fence_parse_short n m hn hm lt,count_iff w n m e]
      exact body_iff w m
  · have no := mt (case_iff w).mpr h
    simp only [not_or] at no
    simp [format,h,no.1,no.2]

theorem tree_meet : FiniteMeet (fun w => twoRuns w ∧ treeChoice w) :=
  FiniteMeet.two format_indexed length_indexed tree_iff

end CM.Sync.Choices
