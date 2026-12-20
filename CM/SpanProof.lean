import CM.SpanIG

/-!
# Backtick widths of actual indexed productions

These equivalences concern all trees in the finite grammar, independently
of the guided certificate construction or any CommonMark semantic action.
-/
namespace CM.SpanIG

private def headSym : R → Sym
  | .copy x _ | .push x .. | .pop x .. => x

private def alternatives (x : Sym) : Cert :=
  grammar.rules.filter fun r => decide (headSym r = x)

private def step (s : List Flag) (w : List Tok) : R → Prop
  | .copy _ rhs => grammar.Expands s rhs w
  | .push _ y f => grammar.Derives y (f :: s) w
  | .pop _ f rhs => match s with
    | [] => False
    | a :: t => a = f ∧ grammar.Expands t rhs w

private theorem via (x : Sym) (s : List Flag) (w : List Tok) :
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

private theorem prefixed (s : List Flag) (w : List Tok) (x : Sym) :
    grammar.Expands s [.inr .tick, .inl x] w ↔
    ∃ u, w = .tick :: u ∧ grammar.Derives x s u := by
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

set_option maxHeartbeats 1500000
private theorem eqRules : alternatives .equal =
    [.pop .equal .unit [.inr .tick,.inl .equal], .pop .equal .bottom []] := by decide

private theorem shortRules : alternatives .shorter =
    [.pop .shorter .unit [.inr .tick,.inl .shorter], .pop .shorter .unit []] := by decide

private theorem startRules : alternatives .shortStart =
    [.pop .shortStart .unit [.inr .tick,.inl .shorter]] := by decide

private theorem longRules : alternatives .longer =
    [.pop .longer .unit [.inr .tick,.inl .longer],
     .pop .longer .bottom [.inr .tick,.inl (.many .ticks)]] := by decide

def widthStack (n : Nat) := List.replicate n Flag.unit ++ [.bottom]

private theorem succ (n : Nat) : widthStack (n+1) = .unit :: widthStack n := by
  simp [widthStack, List.replicate_succ]

theorem equal_iff (n : Nat) (w : List Tok) :
    grammar.Derives .equal (widthStack n) w ↔ w = List.replicate n .tick := by
  induction n generalizing w with
  | zero =>
    rw [via, eqRules]
    simp [step, widthStack, eps]
  | succ n ih =>
    rw [via, eqRules, succ]
    simp [step, prefixed, ih, List.replicate_succ]

private theorem shorter_iff (n : Nat) (w : List Tok) :
    grammar.Derives .shorter (widthStack n) w ↔
    ∃ m, m < n ∧ w = List.replicate m .tick := by
  induction n generalizing w with
  | zero =>
    rw [via, shortRules]
    simp [step, widthStack]
  | succ n ih =>
    rw [via, shortRules, succ]
    simp [step, prefixed, eps, ih]
    constructor
    · rintro (⟨u,rfl,m,h,rfl⟩ | rfl)
      · exact ⟨m+1, by omega, (List.replicate_succ ..).symm⟩
      · exact ⟨0, by omega, rfl⟩
    · rintro ⟨_|m, h, rfl⟩
      · right; rfl
      · left; exact ⟨_, List.replicate_succ .., m, by omega, rfl⟩

theorem shortStart_iff (n : Nat) (w : List Tok) :
    grammar.Derives .shortStart (widthStack n) w ↔
    ∃ m, 0 < m ∧ m < n ∧ w = List.replicate m .tick := by
  rw [via, startRules]
  cases n with
  | zero => simp [step, widthStack]
  | succ n =>
    rw [succ]
    simp [step, prefixed, shorter_iff]
    constructor
    · rintro ⟨u,rfl,m,h,rfl⟩
      exact ⟨m+1, by omega, by omega, (List.replicate_succ ..).symm⟩
    · rintro ⟨_|m, h, h', rfl⟩
      · omega
      · exact ⟨_, List.replicate_succ .., m, by omega, rfl⟩

private theorem oneRules : alternatives (.one .ticks) =
    [.copy (.one .ticks) [.inr .tick]] := by decide

private theorem manyRules : alternatives (.many .ticks) =
    [.copy (.many .ticks) [.inl (.one .ticks), .inl (.many .ticks)],
     .copy (.many .ticks) []] := by decide

private theorem one_iff (s : List Flag) (w : List Tok) :
    grammar.Derives (.one .ticks) s w ↔ w = [.tick] := by
  rw [via, oneRules]
  simp [step]
  constructor
  · intro h
    cases h with
    | terminal h => cases h; rfl
  · rintro rfl; exact .terminal .nil

private theorem ticks_cons (s : List Flag) (w : List Tok) :
    grammar.Expands s [.inl (.one .ticks),.inl (.many .ticks)] w ↔
    ∃ u, w = .tick :: u ∧ grammar.Derives (.many .ticks) s u := by
  constructor
  · intro h
    cases h with
    | child one h =>
      obtain rfl := (one_iff ..).mp one
      cases h with
      | child h e =>
        cases e
        exact ⟨_, by simp, h⟩
  · rintro ⟨u, rfl, h⟩
    exact .child ((one_iff ..).mpr rfl) (by simpa using (IG.Grammar.Expands.child h .nil))

private theorem ticks_iff (s : List Flag) (w : List Tok) :
    grammar.Derives (.many .ticks) s w ↔ ∃ m, w = List.replicate m .tick := by
  induction w with
  | nil => rw [via, manyRules]; simp [step, eps]
  | cons t w ih =>
    rw [via, manyRules]
    simp [step, eps, ticks_cons]
    constructor
    · rintro ⟨u,⟨rfl,rfl⟩, h⟩
      obtain ⟨m,rfl⟩ := ih.mp h
      exact ⟨m+1, (List.replicate_succ ..).symm⟩
    · rintro ⟨_|m, h⟩
      · contradiction
      · rw [List.replicate_succ] at h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact ⟨_, ⟨rfl,rfl⟩,ih.mpr ⟨m,rfl⟩⟩

theorem longer_iff (n : Nat) (w : List Tok) :
    grammar.Derives .longer (widthStack n) w ↔
    ∃ m, n < m ∧ w = List.replicate m .tick := by
  induction n generalizing w with
  | zero =>
    rw [via, longRules]
    simp [step, widthStack, prefixed, ticks_iff]
    constructor
    · rintro ⟨u,rfl,m,rfl⟩
      exact ⟨m+1, by omega, (List.replicate_succ ..).symm⟩
    · rintro ⟨_|m, h, rfl⟩
      · omega
      · exact ⟨_, List.replicate_succ .., m, rfl⟩
  | succ n ih =>
    rw [via, longRules, succ]
    simp [step, prefixed, ih]
    constructor
    · rintro ⟨u,rfl,m,h,rfl⟩
      exact ⟨m+1, by omega, (List.replicate_succ ..).symm⟩
    · rintro ⟨_|m, h, rfl⟩
      · omega
      · exact ⟨_, List.replicate_succ .., m, by omega, rfl⟩

/-- A positive interior run is derivable as a candidate exactly when it
does not match the inherited fence width. -/
theorem interior_iff (n m : Nat) (pos : 0 < m) :
    (grammar.Derives .shortStart (widthStack n) (List.replicate m .tick) ∨
     grammar.Derives .longer (widthStack n) (List.replicate m .tick)) ↔ m ≠ n := by
  rw [shortStart_iff, longer_iff]
  constructor
  · rintro (⟨k, _, lt, eq⟩ | ⟨k, lt, eq⟩) <;>
      have := congrArg List.length eq <;> simp only [List.length_replicate] at this <;> omega
  · intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact .inl ⟨m,pos,lt,rfl⟩
    · exact .inr ⟨m,gt,rfl⟩


private theorem ordinary {t : Tok} (h : t ∉ [Tok.tick, .star, .under, .lb, .lf]) :
    IG.Rule.copy (.one .textStart) [.inr t] ∈ grammar.rules := by
  cases t <;> first | decide | exact False.elim (h (by decide))

private theorem singleStar (c : Class) (k : Kind) (t : Tok)
    (h : IG.Rule.copy (.atom k) [.inr t, .inl (.many c)] ∈ grammar.rules)
    (e : IG.Rule.copy (.many c) [] ∈ grammar.rules) :
    grammar.Derives (.atom k) [] [t] := by
  exact .copy h (.terminal (.child (.copy e .nil) .nil))

private theorem single (t : Tok) : ∃ k, grammar.Derives (.atom k) [] [t] := by
  by_cases h : t ∈ [Tok.tick, .star, .under, .lb, .lf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨.code, singleStar .ticks _ _ (by decide) (by decide)⟩
    · exact ⟨.delim, singleStar .stars _ _ (by decide) (by decide)⟩
    · exact ⟨.delim, singleStar .underscores _ _ (by decide) (by decide)⟩
    · have rule : IG.Rule.copy (.atom .link) [.inr .lb] ∈ grammar.rules := by decide
      exact ⟨.link, .copy rule (.terminal .nil)⟩
    · have rule : IG.Rule.copy (.atom .br)
          [.inl (.many .spaces), .inr .lf, .inl (.many .hspace)] ∈ grammar.rules := by decide
      have a : IG.Rule.copy (.many .spaces) [] ∈ grammar.rules := by decide
      have b : IG.Rule.copy (.many .hspace) [] ∈ grammar.rules := by decide
      exact ⟨.br, .copy rule (.child (.copy a .nil) (.terminal (.child (.copy b .nil) .nil)))⟩
  · have rule : IG.Rule.copy (.atom .text)
          [.inl (.one .textStart), .inl (.many .regular)] ∈ grammar.rules := by decide
    have e : IG.Rule.copy (.many .regular) [] ∈ grammar.rules := by decide
    exact ⟨.text, .copy rule (.child (.copy (ordinary h) (.terminal .nil)) (.child (.copy e .nil) .nil))⟩

private theorem nextRule (k : Kind) :
    IG.Rule.copy .span [.inl (.atom k), .inl .span] ∈ grammar.rules := by
  cases k <;> decide

/-- The weak language of the projected grammar is universal. A segmentation
into singletons witnesses weak generation, without any assertion that this is
the canonical segmentation or that it passes the action checks. -/
theorem universal (w : List Tok) : grammar.Generates w := by
  change grammar.Derives .span [] w
  induction w with
  | nil =>
    have h : IG.Rule.copy .span [] ∈ grammar.rules := by decide
    exact .copy h .nil
  | cons t ts ih =>
    obtain ⟨k, h⟩ := single t
    exact .copy (nextRule k) (.child h (by simpa using IG.Grammar.Expands.child ih .nil))

end CM.SpanIG
