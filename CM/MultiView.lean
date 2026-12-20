import CM.Multi
import CM.LowerBound

/-!
# Multiple candidate closing fences

The observer reads only the first node of the resolved tree. It checks
whether an x occurs in the literal text of a code block. No line numbers,
counts, or positions in the original source are available to it.
-/
namespace CM.Multi
open BlockGrammar

def seesX (doc : Document) : Prop :=
  match doc.head? with
  | some (.code _ body) => 'x' ∈ body.toList
  | _ => False

def Observed (w : Chars) : Prop := ∃ ts, Parses (String.mk w) ts ∧ seesX ts

theorem observed_parse (w : Chars) : Observed w ↔ seesX (parse (String.mk w)) := by
  simp [Observed, parses_iff]

private def multiLines (n : Nat) (ms : List Nat) : Source :=
  (ticks n :: (ms.map ticks ++ [['x']])).toArray

private theorem line_count (n : Nat) (ms : List Nat) :
    (multiLines n ms).size = ms.length + 2 := by
  simp [multiLines]

private theorem current_line {src : Source} {i : Nat} {xs : List Chars} {u : Chars}
    (h : src.toList.drop i = u :: xs) : src[i]! = u := by
  have h' := congrArg List.head? h
  rw [List.head?_drop, Array.getElem?_toList] at h'
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp h'
  exact (getElem!_pos src i hi).trans he

private theorem appended_x (out : Array String) (s : String) :
    'x' ∈ (String.join (out.push s).toList).toList ↔
    'x' ∈ (String.join out.toList).toList ∨ 'x' ∈ s.toList := by
  simp [String.join, List.foldl_append]

/-- The invariant says that all lines already consumed contain no x. If
any candidate closes the fence then the last line is unreachable within
this literal. Otherwise every candidate is retained, and so is x. -/
private theorem body_iff (n : Nat) (h : 3 ≤ n) (src : Source) (ms : List Nat)
    (i : Nat) (out : Array String)
    (rest : src.toList.drop (i+1) = ms.map ticks ++ [['x']])
    (clean : 'x' ∉ (String.join out.toList).toList) :
    'x' ∈ (String.join (literalBody (.fence (fHeader n)) src #[] 0 (fLine n)
      (ms.length+1) (i+1) out).1.toList).toList ↔ ∀ m ∈ ms, m < n := by
  induction ms generalizing i out with
  | nil =>
    have e : src[i+1]! = ['x'] := current_line rest
    have hx : (fHeader n).closes ⟨['x'], 0⟩ = false := by
      change (decide (n ≤ 0) && _) = false
      simp [show ¬ n ≤ 0 by omega]
    rw [literal_step, e, hx]
    change ('x' ∈ (String.join (out.push "x\n").toList).toList) ↔ _
    rw [appended_x]
    simp
  | cons m ms ih =>
    have e : src[i+1]! = ticks m := current_line rest
    have test : (fHeader n).closes ⟨ticks m, 0⟩ = decide (n ≤ m) := fence_closes n m
    rw [literal_step, e, test]
    simp only [decide_eq_true_eq]
    by_cases close : n ≤ m
    · simp [close, Nat.not_lt.mpr close]
      exact clean
    · rw [if_neg close]
      simp only [List.length_cons, List.forall_mem_cons, Nat.lt_of_not_ge close, true_and]
      apply ih
      · rw [← List.tail_drop, rest]
        rfl
      · rw [appended_x]
        simp [ticks, List.mem_replicate]
        exact clean

private def text (n : Nat) (ms : List Nat) : String :=
  String.join (literalBody (.fence (fHeader n)) (multiLines n ms) #[] 0 (fLine n)
    (ms.length+1) 1 #[]).1.toList

private theorem text_iff (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    'x' ∈ (text n ms).toList ↔ ∀ m ∈ ms, m < n := by
  apply body_iff n h (multiLines n ms) ms 0 #[]
  · simp [multiLines]
  · simp [String.join]

private theorem first_instruction (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    ∃ c, instruction (multiLines n ms) root (root.beginAt {}) = .advance c ∧
      c.seq.done.reverse.head? = some (.code (fHeader n).info (text n ms)) := by
  have head : (multiLines n ms)[0]! = ticks n := current_line (xs := ms.map ticks ++ [['x']]) (by simp [multiLines])
  have v : root.current (multiLines n ms) 0 = ⟨fLine n, none⟩ := by
    change view #[] (multiLines n ms)[0]! = _
    rw [head]
    rfl
  have cur : (root.beginAt {}).pos = 0 := rfl
  have pos : ¬ (0 ≥ ms.length + 2) := by omega
  simp only [instruction, cur, line_count, pos, ↓reduceIte, v, fence_opens n h]
  change ∃ c, emitLiteral (.fence (fHeader n)) (multiLines n ms) #[] (fLine n)
    (root.beginAt {}) = .advance c ∧ _
  have lit : (literal (.fence (fHeader n)) (multiLines n ms) #[] 0 (fLine n)).1 =
      .code (fHeader n).info (text n ms) := by
    unfold literal
    rw [line_count]
    rfl
  unfold emitLiteral
  exact ⟨_, rfl, congrArg some lit⟩

private theorem split_lf (u v line : Chars) (acc : Source) (h : '\n' ∉ u) :
    splitLines (u ++ '\n' :: v) line acc =
      splitLines v [] (acc.push (line.reverse ++ u)) := by
  induction u generalizing line with
  | nil => simp [splitLines]
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitLines, Ne.symm h.1, ih _ h.2]

private theorem split_middle (ms : List Nat) (acc : Source) :
    splitLines ((ms.flatMap (fun m => ticks m ++ ['\n'])) ++ ['x','\n']) [] acc =
      (acc.toList ++ (ms.map ticks ++ [['x']])).toArray := by
  induction ms generalizing acc with
  | nil => simp [splitLines, ← Array.push_toList]
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [split_lf _ _ _ _ (by simp [ticks, List.mem_replicate]), ih]
    simp

private theorem source_input (n : Nat) (ms : List Nat) :
    splitSource (normalize (String.mk (source n ms))) = multiLines n ms := by
  have clean : ∀ c ∈ source n ms, c ≠ '\r' ∧ c ≠ '\x00' := by
    intro c h
    simp [source, ticks, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | rfl | ⟨m, _, ⟨_, rfl⟩ | rfl⟩ | rfl | rfl <;> decide
  rw [normalize_clean clean]
  simp only [splitSource, show ∀ xs, (String.mk xs).toList = xs from fun _ => rfl,
    source, List.append_assoc, List.cons_append, List.nil_append]
  rw [split_lf _ _ _ _ (by simp [ticks, List.mem_replicate]), split_middle]
  simp [multiLines]

private theorem first_code_head (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    (parse (String.mk (source n ms))).head? =
      some (.code (fHeader n).info (text n ms)) := by
  let src := normalize (String.mk (source n ms))
  have input : splitSource src = multiLines n ms := source_input n ms
  let result := run (splitSource src) root (src.length + 1) (splitSource src).size (root.beginAt {})
  have fst : result.seq.finish.reverse.head? = some (.code (fHeader n).info (text n ms)) := by
    obtain ⟨next, step, saved⟩ := first_instruction n ms h
    unfold result
    rw [input, run, line_count, drive, step]
    exact stable _ _ _ _ next _ saved
  change (result.seq.finish.reverse.map (resolveBlock (inlines result.refs))).head? = _
  rw [List.head?_map, fst, Option.map, resolveBlock]

/-- All and only the inputs for which no candidate closes the initial
fence satisfy the observation. The widths and number of lines are unbounded. -/
theorem observed_iff (n : Nat) (ms : List Nat) (h : 3 ≤ n) :
    Observed (source n ms) ↔ ∀ m ∈ ms, m < n := by
  rw [observed_parse, seesX, first_code_head n ms h]
  exact text_iff n ms h

theorem raw_observed (w : Chars) :
    Raw w ↔ Observed w ∧ ∃ n ms, w = source n ms ∧ 3 ≤ n := by
  constructor
  · rintro ⟨n, ms, rfl, h, ok⟩
    exact ⟨(observed_iff n ms h).mpr ok, n, ms, rfl, h⟩
  · rintro ⟨obs, n, ms, rfl, h⟩
    exact ⟨n, ms, rfl, h, (observed_iff n ms h).mp obs⟩

end CM.Multi
