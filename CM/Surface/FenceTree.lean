import CM.Surface.Interpret
import CM.MultiView

/-!
# The surface syntax of an unclosed fence

When every candidate is shorter, the first block consumes *all*
remaining lines. Its payload contains all of them literally, there
are no definition events, and its single node exhausts the document.
The negative direction only needs the existing first-node observer.
-/
namespace CM.Surface.FenceIG
open BlockGrammar Whole.References Multi

def content (ms : List Nat) := ms.flatMap (fun m => ticks m ++ ['\n']) ++ ['x','\n']

private theorem body (n : Nat) (h : 3 ≤ n) (src : Source) (ms : List Nat)
    (i : Nat) (out : Array String)
    (rest : src.toList.drop (i+1) = ms.map ticks ++ [['x']])
    (short : ∀ m ∈ ms, m < n) :
    let b := literalBody (.fence (fHeader n)) src #[] 0 (fLine n) (ms.length+1) (i+1) out
    (String.join b.1.toList).toList = (String.join out.toList).toList ++ content ms ∧
      b.2 = i + ms.length + 2 := by
  induction ms generalizing i out with
  | nil =>
    have e : src[i+1]! = ['x'] := current_line rest
    have hx : (fHeader n).closes ⟨['x'], 0⟩ = false := by
      change (decide (n ≤ 0) && _) = false
      simp [show ¬ n ≤ 0 by omega]
    rw [literal_step, e, hx]
    simp [literalBody,String.join,content]
  | cons m ms ih =>
    have e : src[i+1]! = ticks m := current_line rest
    have test : (fHeader n).closes ⟨ticks m, 0⟩ = false :=
      (fence_closes n m).trans (decide_eq_false (Nat.not_le.mpr (short m (by simp))))
    rw [literal_step, e, test, if_neg Bool.false_ne_true]
    have t := ih (i+1) (out.push (String.mk (ticks m) ++ "\n"))
      (by rw [← List.tail_drop, rest]; rfl)
      (fun k hk => short k (by simp [hk]))
    refine ⟨t.1.trans ?_,t.2.trans (by simp; omega)⟩
    simp [content, String.join, List.append_assoc]

private theorem literal_eq (n : Nat) (ms : List Nat) (hn : 3 ≤ n)
    (h : ∀ m ∈ ms, m < n) :
    BlockGrammar.literal (.fence (fHeader n)) (multiLines n ms) #[] 0 (fLine n) =
      (.code (fHeader n).info (String.mk (content ms)),ms.length + 2) := by
  have e := body n hn (multiLines n ms) ms 0 #[] (by simp [multiLines]) h
  let p := literalBody (.fence (fHeader n)) (multiLines n ms) #[] 0 (fLine n)
    (ms.length+1) 1 #[]
  have value : String.join p.1.toList = String.mk (content ms) :=
    congrArg String.mk (show (String.join p.1.toList).toList = content ms from e.1)
  have position : p.2 = ms.length + 2 := by simpa using e.2
  unfold BlockGrammar.literal
  rw [line_count]
  change (Block.code _ (String.join p.1.toList), p.2) = _
  rw [value,position]

private theorem dispatch_eq (n : Nat) (ms : List Nat) (hn : 3 ≤ n)
    (h : ∀ m ∈ ms, m < n) :
    dispatch (multiLines n ms) root ⟨{},0,[]⟩ =
      .advance ⟨({} : Sequence).add (some (.code (fHeader n).info (String.mk (content ms)))),
        ms.length + 2,[]⟩ := by
  have head : (multiLines n ms)[0]! = ticks n :=
    current_line (xs := ms.map ticks ++ [['x']]) (by simp [multiLines])
  have v : root.current (multiLines n ms) 0 = ⟨fLine n, none⟩ := by
    change view #[] (multiLines n ms)[0]! = _
    rw [head]
    rfl
  simp only [dispatch,line_count,show ¬ (0 ≥ ms.length + 2) by omega,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte,v,fence_opens n hn,emit,show root.path = #[] from rfl,literal_eq n ms hn h]

theorem extract_eq (n : Nat) (ms : List Nat) (hn : 3 ≤ n) (h : ∀ m ∈ ms, m < n) :
    extract (normalize (String.mk (source n ms))) =
      ([.code (fHeader n).info (String.mk (content ms))],[]) := by
  unfold extract
  simp only [source_input, line_count, walk, siblings]
  have e := dispatch_eq n ms hn h
  unfold root at e
  rw [e]
  let step := Progress.mk (({} : Sequence).add (some (.code (fHeader n).info
    (String.mk (content ms))))) (ms.length + 2) []
  have stop : dispatch (multiLines n ms) ⟨#[],0,none⟩ step = .stop := by
    rw [dispatch,if_pos (by rw [line_count];exact Nat.le_refl _)]
  unfold step at stop
  simp only [siblings,stop]
  rfl

theorem parse_eq (n : Nat) (ms : List Nat) (hn : 3 ≤ n) (h : ∀ m ∈ ms, m < n) :
    parse (String.mk (source n ms)) =
      ⟨[],[.code (fHeader n).info (String.mk (content ms))]⟩ := by
  simp only [parse,extract_eq n ms hn h,build,List.map_cons,List.map_nil,tree]

theorem code (n : Nat) (ms : List Nat) (hn : 3 ≤ n) (h : ∀ m ∈ ms, m < n) :
    ∃ i s, parse (String.mk (source n ms)) = ⟨[],[.code i s]⟩ :=
  ⟨_,_,parse_eq n ms hn h⟩

theorem code_iff (n : Nat) (ms : List Nat) (hn : 3 ≤ n) :
    (∃ i s, parse (String.mk (source n ms)) = ⟨[],[.code i s]⟩ ∧ 'x' ∈ s.toList) ↔
    ∀ m ∈ ms, m < n := by
  constructor
  · rintro ⟨i,s,e,hx⟩
    rw [← observed_iff n ms hn,observed_parse,← interpret_parse,e]
    simpa [interpret,evalTree,seesX] using hx
  · intro h
    exact ⟨_,_,parse_eq n ms hn h,by simp [content]⟩

end CM.Surface.FenceIG
