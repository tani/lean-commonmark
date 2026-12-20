import CM.PageRules

/-!
# Block fence widths of actual indexed productions

These equivalences concern all trees in the finite grammar, independently
of the guided certificate construction or any CommonMark semantic action.
-/
namespace CM.PageIG

private def headSym : R → N
  | .copy x _ | .push x .. | .pop x .. => x

private def alternatives (x : N) : Cert :=
  grammar.rules.filter fun r => decide (headSym r = x)

private def step (s : List Flag) (w : List Tok) : R → Prop
  | .copy _ rhs => grammar.Expands s rhs w
  | .push _ y f => grammar.Derives y (f :: s) w
  | .pop _ f rhs => match s with
    | [] => False
    | a :: t => a = f ∧ grammar.Expands t rhs w

private theorem via (x : N) (s : List Flag) (w : List Tok) :
    grammar.Derives x s w ↔ ∃ r ∈ alternatives x, step s w r := by
  simp only [alternatives, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    cases h with
    | copy mem h => exact ⟨_, ⟨mem, rfl⟩, h⟩
    | push mem h => exact ⟨_, ⟨mem, rfl⟩, h⟩
    | pop mem h => exact ⟨_, ⟨mem, rfl⟩, rfl, h⟩
  · rintro ⟨r, ⟨mem, rfl⟩, h⟩
    cases r with
    | copy => exact .copy mem h
    | push => exact .push mem h
    | pop =>
      cases s with
      | nil => exact False.elim h
      | cons =>
        obtain ⟨rfl,h⟩ := h
        exact .pop mem h

private theorem eps (s : List Flag) (w : List Tok) :
    grammar.Expands s [] w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

private theorem prefixed (c : Tok) (s : List Flag) (w : List Tok) (x : N) :
    grammar.Expands s [.inr c, .inl x] w ↔
    ∃ u, w = c :: u ∧ grammar.Derives x s u := by
  constructor
  · intro h
    cases h with
    | terminal rest =>
      cases rest with
      | child h e =>
        cases e
        exact ⟨_, by simp, h⟩
  · rintro ⟨u, rfl, h⟩
    exact .terminal (by simpa using (IG.Grammar.Expands.child h .nil))

private theorem single (s : List Flag) (w : List Tok) (x : N) :
    grammar.Expands s [.inl x] w ↔ grammar.Derives x s w := by
  constructor
  · intro h
    cases h with
    | child h r =>
      cases r
      simpa using h
  · intro h
    simpa using (IG.Grammar.Expands.child h .nil)

set_option maxHeartbeats 2000000

private theorem shortRules (c : Tok) (hc : c = .wave ∨ c = .back) :
    alternatives (.short c) = [short1 c, short0 c] := by
  rcases hc with rfl|rfl <;> decide

private theorem longRules (c : Tok) (hc : c = .wave ∨ c = .back) :
    alternatives (.long c) = [long1 c, long0 c] := by
  rcases hc with rfl|rfl <;> decide

private theorem sameRules (c : Tok) (hc : c = .wave ∨ c = .back) :
    alternatives (.same c) = [same1 c, same0 c] := by
  rcases hc with rfl|rfl <;> decide

def widthStack (n : Nat) (path : List Flag) := List.replicate n Flag.mark ++ .base :: path

private theorem width_succ (n : Nat) (path : List Flag) :
    widthStack (n+1) path = .mark :: widthStack n path := by
  simp [widthStack, List.replicate_succ]

private theorem same_iff (c : Tok) (hc : c = .wave ∨ c = .back)
    (s : List Flag) (w : List Tok) :
    grammar.Derives (.same c) s w ↔ ∃ m, w = List.replicate m c := by
  induction w with
  | nil =>
    rw [via, sameRules c hc]
    simp [same1, same0, step, eps, v, t]
  | cons d w ih =>
    rw [via, sameRules c hc]
    simp [same1, same0, step, eps, prefixed, v, t]
    constructor
    · rintro ⟨u,⟨rfl,rfl⟩, h⟩
      obtain ⟨m,rfl⟩ := ih.mp h
      exact ⟨m+1, (List.replicate_succ ..).symm⟩
    · rintro ⟨_|m, h⟩
      · contradiction
      · rw [List.replicate_succ] at h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact ⟨_, ⟨rfl,rfl⟩,ih.mpr ⟨m,rfl⟩⟩

/-- The non-closing case must consume a final index for short0. -/
theorem short_word (c : Tok) (hc : c = .wave ∨ c = .back)
    (n : Nat) (path : List Flag) (w : List Tok) :
    grammar.Derives (.short c) (widthStack n path) w ↔
    ∃ m, m < n ∧ w = List.replicate m c := by
  induction n generalizing w with
  | zero =>
    rw [via, shortRules c hc]
    simp [short1, short0, step, widthStack]
  | succ n ih =>
    rw [via, shortRules c hc, width_succ]
    simp [short1, short0, step, v, t, prefixed, eps, ih]
    constructor
    · rintro (⟨u,rfl,m,h,rfl⟩ | rfl)
      · exact ⟨m+1, by omega, (List.replicate_succ ..).symm⟩
      · exact ⟨0, by omega, rfl⟩
    · rintro ⟨_|m, h, rfl⟩
      · right; rfl
      · left; exact ⟨_, List.replicate_succ .., m, by omega, rfl⟩

/-- The base marker is reachable only after generating every required
marker. Above that minimum, the same nonterminal generates the surplus. -/
theorem long_word (c : Tok) (hc : c = .wave ∨ c = .back)
    (n : Nat) (path : List Flag) (w : List Tok) :
    grammar.Derives (.long c) (widthStack n path) w ↔
    ∃ m, n ≤ m ∧ w = List.replicate m c := by
  induction n generalizing w with
  | zero =>
    rw [via, longRules c hc]
    simp [long1, long0, step, v, widthStack, single, same_iff c hc]
  | succ n ih =>
    rw [via, longRules c hc, width_succ]
    simp [long1, long0, step, v, t, prefixed, ih]
    constructor
    · rintro ⟨u,rfl,m,h,rfl⟩
      exact ⟨m+1, by omega, (List.replicate_succ ..).symm⟩
    · rintro ⟨_|m, h, rfl⟩
      · omega
      · exact ⟨_, List.replicate_succ .., m, by omega, rfl⟩

theorem short_iff (c : Tok) (hc : c = .wave ∨ c = .back)
    (n m : Nat) (path : List Flag) :
    grammar.Derives (.short c) (widthStack n path) (List.replicate m c) ↔ m < n := by
  rw [short_word c hc]
  constructor
  · rintro ⟨k,h,eq⟩
    have := congrArg List.length eq
    simp only [List.length_replicate] at this
    omega
  · exact fun h => ⟨m,h,rfl⟩

theorem long_iff (c : Tok) (hc : c = .wave ∨ c = .back)
    (n m : Nat) (path : List Flag) :
    grammar.Derives (.long c) (widthStack n path) (List.replicate m c) ↔ n ≤ m := by
  rw [long_word c hc]
  constructor
  · rintro ⟨k,h,eq⟩
    have := congrArg List.length eq
    simp only [List.length_replicate] at this
    omega
  · exact fun h => ⟨m,h,rfl⟩

end CM.PageIG
