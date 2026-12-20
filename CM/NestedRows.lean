import CM.Nested

/-!
# Nonblank rows under nested list items

Each complete item consumes exactly two columns. If an item is missing,
the literal stops before the sentinel. Excess columns survive the fence's
zero-column dedent and are observable in the code body.
-/
namespace CM.Nested
open BlockGrammar

private def walk (n : Nat) (start : Line) : View := Id.run do
  let mut l := start
  for frame in path n do
    let some p := derive containerRules (frame, l) | return ⟨l, some frame⟩
    l := p
  return ⟨l, none⟩

private theorem walk_step (n : Nat) (l : Line) :
    walk (n+1) l = match derive containerRules (.item 2,l) with
      | some p => walk n p
      | none => ⟨l,some (.item 2)⟩ := by
  simp only [walk, path, List.replicate_succ, List.forIn_toArray, List.forIn_cons]
  cases h : derive containerRules (.item 2,l) <;> rfl

private theorem step2 (m col : Nat) (c : Char) :
    derive containerRules (.item 2,⟨row (m+2) c,col⟩) =
      some ⟨row m c, col+2⟩ := by
  simp only [row, List.replicate_succ, List.cons_append]
  cases m <;> simp [containerRules, derive, rule, Line.strip, stripColumns, widthAt,
    space, List.replicate_succ]

private theorem missing {c : Char} (hc : c = 'x' ∨ c = 'y') (m col : Nat)
    (h : m < 2) : derive containerRules (.item 2,⟨row m c,col⟩) = none := by
  rcases hc with rfl|rfl <;> obtain _|_|m := m <;>
    first | omega | simp [row, containerRules, derive, rule, Line.strip, stripColumns, widthAt,
      space, Line.blank, List.replicate_succ]

private theorem walk_ok {n m : Nat} (h : 2*n ≤ m) (col : Nat) (c : Char) :
    walk n ⟨row m c, col⟩ = ⟨⟨row (m - 2*n) c, col + 2*n⟩,none⟩ := by
  induction n generalizing m col with
  | zero => simp; rfl
  | succ n ih =>
    obtain _|_|k := m <;> try omega
    rw [walk_step, step2]
    simp only
    rw [ih (by omega), show k+2 - 2*(n+1) = k - 2*n by omega,
      show col+2 + 2*n = col + 2*(n+1) by omega]

private theorem walk_short {n m : Nat} (h : m < 2*n) (col : Nat)
    {c : Char} (hc : c = 'x' ∨ c = 'y') :
    (walk n ⟨row m c, col⟩).missing.isSome = true := by
  induction n generalizing m col with
  | zero => omega
  | succ n ih =>
    rw [walk_step]
    by_cases short : m < 2
    · rw [missing hc m col short]; rfl
    · obtain _|_|k := m <;> try omega
      rw [step2]
      exact ih (by omega) _

private theorem keeps (k col : Nat) {c : Char} (hc : c = 'x' ∨ c = 'y') :
    (derive literalRules (.fence (fHeader 3), ⟨row k c, col⟩)).getD .stop =
      .keep (String.mk (row k c)) := by
  rcases hc with rfl|rfl <;> obtain _|_|_|_|k := k <;> rfl

private def runRows (src : Source) (n fuel pos : Nat) (out : Array String) :=
  literalBody (.fence (fHeader 3)) src (path n) 0 ⟨ticks 3,2*n⟩ fuel pos out

private theorem get_row {src : Source} {i : Nat} {xs : List Chars} {u : Chars}
    (h : src.toList.drop i = u :: xs) : src[i]! = u := by
  have h' := congrArg List.head? h
  rw [List.head?_drop, Array.getElem?_toList] at h'
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp h'
  exact (getElem!_pos src i hi).trans he

private theorem run_step {src : Source} {m i : Nat} (n fuel : Nat)
    (out : Array String) {c : Char} (hc : c = 'x' ∨ c = 'y')
    (rowAt : src[i+1]! = row m c) :
    runRows src n (fuel+1) (i+1) out =
      if 2*n ≤ m then runRows src n fuel (i+2)
        (out.push (String.mk (row (m - 2*n) c) ++ "\n")) else (out, i+1) := by
  unfold runRows
  rw [literalBody]
  simp only [show (i+1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte, rowAt]
  have viewEq : view (path n) (row m c) = walk n ⟨row m c,0⟩ := rfl
  rw [viewEq]
  by_cases ok : 2*n ≤ m
  · rw [walk_ok ok]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, keeps _ _ hc, ok]
  · rw [walk_short (Nat.lt_of_not_ge ok) 0 hc, if_neg ok]
    rfl

private theorem mem_push (out : Array String) (s : String) (c : Char) :
    c ∈ (String.join (out.push s).toList).toList ↔
    c ∈ (String.join out.toList).toList ∨ c ∈ s.toList := by
  simp [String.join, List.foldl_append]

private theorem run_iff (n j : Nat) (src : Source) (ms : List Nat)
    (i : Nat) (out : Array String)
    (rest : src.toList.drop (i+1) =
      (ms.map (fun m => row m 'x') ++ [row j 'y']))
    (fresh : 'y' ∉ (String.join out.toList).toList) :
    Clean (String.join (runRows src n (ms.length+1) (i+1) out).1.toList) ↔
      ' ' ∉ (String.join out.toList).toList ∧ (∀ m ∈ ms, m = 2*n) ∧ j = 2*n := by
  induction ms generalizing i out with
  | nil =>
    have here : src[i+1]! = row j 'y' := get_row rest
    rw [List.length_nil, run_step n 0 out (.inr rfl) here]
    by_cases ok : 2*n ≤ j
    · rw [if_pos ok]
      change Clean (String.join (out.push _).toList) ↔ _
      rw [Clean, mem_push, mem_push]
      simp [row, List.mem_replicate]
      omega
    · rw [if_neg ok]
      simp [Clean, fresh, show j ≠ 2*n by omega]
      exact fun hy => (fresh hy).elim
  | cons m ms ih =>
    have here : src[i+1]! = row m 'x' := get_row rest
    rw [List.length_cons, run_step n (ms.length+1) out (.inl rfl) here]
    by_cases ok : 2*n ≤ m
    · rw [if_pos ok]
      have tail : src.toList.drop (i+2) =
          (ms.map (fun m => row m 'x') ++ [row j 'y']) := by
        rw [← List.tail_drop, rest]
        rfl
      rw [ih (i+1) _ tail (by rw [mem_push]; simp [row, List.mem_replicate]; exact fresh)]
      rw [mem_push]
      simp [row, List.mem_replicate]
      constructor
      · rintro ⟨⟨a,b⟩, c,d⟩
        exact ⟨a,⟨by omega,c⟩,d⟩
      · rintro ⟨a,⟨b,c⟩,d⟩
        exact ⟨⟨a,by omega⟩,c,d⟩
    · rw [if_neg ok]
      simp [Clean, fresh, show m ≠ 2*n by omega]
      exact fun hy => (fresh hy).elim

theorem clean_iff (n : Nat) (ms : List Nat) (j : Nat) :
    Clean (text n ms j) ↔ (∀ m ∈ ms, m = 2*n) ∧ j = 2*n := by
  have h := run_iff n j (lines n ms j) ms 0 #[] (by simp [lines]) (by simp [String.join])
  simpa [text, runRows, String.join] using h

end CM.Nested
