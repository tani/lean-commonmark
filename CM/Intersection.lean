import CM.Pumping
import CM.Fence

/-!
# Restricting a grammar to a regular family of CommonMark inputs

The automaton accepts exactly the four-line sample format with at least
three initial tildes. We intersect any given CNF grammar with this DFA by
annotating every variable with the states at the two ends of its yield.
-/
namespace CM
namespace FenceDFA

inductive State where
  | start | one | two | first | second | third | wantX | wantLF | done | dead
  deriving DecidableEq, Repr
open State

def step : State → Char → State
  | start, c => if c = '~' then one else dead
  | one, c => if c = '~' then two else dead
  | two, c => if c = '~' then first else dead
  | first, c => if c = '~' then first else if c = '\n' then second else dead
  | second, c => if c = '~' then second else if c = '\n' then third else dead
  | third, c => if c = '~' then third else if c = '\n' then wantX else dead
  | wantX, c => if c = 'x' then wantLF else dead
  | wantLF, c => if c = '\n' then done else dead
  | done, _ | dead, _ => dead

def run (q : State) (w : Chars) : State := w.foldl step q

theorem run_append (q : State) (u v : Chars) :
    run q (u ++ v) = run (run q u) v := List.foldl_append

private theorem dead_end (w : Chars) : run dead w ≠ done := by
  induction w with
  | nil => decide
  | cons c cs ih => exact ih

private theorem end_iff (w : Chars) : run done w = done ↔ w = [] := by
  cases w with
  | nil => simp [run]
  | cons c cs => exact iff_of_false (dead_end cs) (by simp)

private theorem need (q r : State) (c : Char) (hn : q ≠ done)
    (h : ∀ d, step q d = if d = c then r else dead) (w : Chars) :
    run q w = done ↔ ∃ u, w = c :: u ∧ run r u = done := by
  cases w with
  | nil => simp [run, hn]
  | cons x xs =>
    change run (step q x) xs = done ↔ _
    by_cases e : x = c
    · simp [h, e]
    · simp [h, e, dead_end]

private theorem band (q r : State) (hn : q ≠ done)
    (h : ∀ d, step q d = if d = '~' then q else if d = '\n' then r else dead) (w : Chars) :
    run q w = done ↔ ∃ n u, w = ticks n ++ ['\n'] ++ u ∧ run r u = done := by
  constructor
  · induction w with
    | nil => simp [run, hn]
    | cons x xs ih =>
      change run (step q x) xs = done → _
      intro ok
      by_cases e : x = '~'
      · simp only [h, e, if_true] at ok
        obtain ⟨n, u, eq, tail⟩ := ih ok
        exact ⟨n+1, u, by simp [ticks, e, eq, List.replicate_succ], tail⟩
      · by_cases f : x = '\n'
        · exact ⟨0, xs, by simp [ticks, f], by simpa [h, e, f] using ok⟩
        · simp [h, e, f, dead_end] at ok
  · rintro ⟨n, u, rfl, ok⟩
    induction n with
    | zero =>
      change run (step q '\n') u = done
      simpa [h] using ok
    | succ n ih =>
      change run (step q '~') _ = done
      simpa [h] using ih

theorem accepts_iff (w : Chars) :
    run start w = done ↔ ∃ n m k, w = sample n m k ∧ 3 ≤ n := by
  have h₁ := need start one '~' (by decide) (fun _ => rfl)
  have h₂ := need one two '~' (by decide) (fun _ => rfl)
  have h₃ := need two first '~' (by decide) (fun _ => rfl)
  have h₄ := band first second (by decide) (fun _ => rfl)
  have h₅ := band second third (by decide) (fun _ => rfl)
  have h₆ := band third wantX (by decide) (fun _ => rfl)
  have h₇ := need wantX wantLF 'x' (by decide) (fun _ => rfl)
  have h₈ := need wantLF done '\n' (by decide) (fun _ => rfl)
  constructor
  · intro hw
    obtain ⟨_, rfl, s₁⟩ := (h₁ _).mp hw
    obtain ⟨_, rfl, s₂⟩ := (h₂ _).mp s₁
    obtain ⟨_, rfl, s₃⟩ := (h₃ _).mp s₂
    obtain ⟨n, _, rfl, s₄⟩ := (h₄ _).mp s₃
    obtain ⟨m, _, rfl, s₅⟩ := (h₅ _).mp s₄
    obtain ⟨k, _, rfl, s₆⟩ := (h₆ _).mp s₅
    obtain ⟨_, rfl, s₇⟩ := (h₇ _).mp s₆
    obtain ⟨_, rfl, s₈⟩ := (h₈ _).mp s₇
    obtain rfl := (end_iff _).mp s₈
    exact ⟨n+3, m, k, by simp [sample, ticks, List.append_assoc, List.replicate_succ], by omega⟩
  · rintro ⟨n, m, k, rfl, hn⟩
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hn
    rw [hi, Nat.add_comm]
    have s₈ := (h₈ ['\n']).mpr ⟨[], rfl, rfl⟩
    have s₇ := (h₇ ['x', '\n']).mpr ⟨_, rfl, s₈⟩
    have s₆ := (h₆ _).mpr ⟨k, _, rfl, s₇⟩
    have s₅ := (h₅ _).mpr ⟨m, _, rfl, s₆⟩
    have s₄ := (h₄ _).mpr ⟨i, _, rfl, s₅⟩
    have s₃ := (h₃ _).mpr ⟨_, rfl, s₄⟩
    have s₂ := (h₂ _).mpr ⟨_, rfl, s₃⟩
    have s₁ := (h₁ _).mpr ⟨_, rfl, s₂⟩
    simpa [sample, ticks, List.append_assoc, List.replicate_succ] using s₁


private def states : List State :=
  [start, one, two, first, second, third, wantX, wantLF, done, dead]

private theorem covers (q : State) : q ∈ states := by
  cases q <;> decide

private def digit : State → Nat
  | start => 0 | one => 1 | two => 2 | first => 3 | second => 4
  | third => 5 | wantX => 6 | wantLF => 7 | done => 8 | dead => 9

private theorem digit_lt (q : State) : digit q < 10 := by cases q <;> decide
private theorem digit_inj {a b : State} : digit a = digit b → a = b := by
  cases a <;> cases b <;> decide

/-- Variable X carrying the automaton transition p → q. -/
def tag (x : Nat) (p q : State) : Nat := 100*x + 10*digit p + digit q

theorem tag_inj {x y : Nat} {p q r s : State} (h : tag x p q = tag y r s) :
    x = y ∧ p = r ∧ q = s := by
  have := digit_lt p
  have := digit_lt q
  have := digit_lt r
  have := digit_lt s
  unfold tag at h
  exact ⟨by omega, digit_inj (by omega), digit_inj (by omega)⟩

/-- Product with the fixed DFA. No empty-word production is needed
    because the initial and sole accepting states differ. -/
def product (g : CNF Char) : CNF Char where
  start := tag g.start start done
  terminal := g.terminal.flatMap fun (x, t) =>
    states.map fun p => (tag x p (step p t), t)
  binary := g.binary.flatMap fun (x, y, z) =>
    states.flatMap fun p => states.flatMap fun q => states.map fun r =>
      (tag x p r, tag y p q, tag z q r)

variable {g : CNF Char}

private theorem terminal {x : Nat} {t : Char} (h : (x, t) ∈ g.terminal) (p : State) :
    (tag x p (step p t), t) ∈ (product g).terminal :=
  List.mem_flatMap.mpr ⟨(x, t), h, List.mem_map.mpr ⟨p, covers p, rfl⟩⟩

private theorem binary {x y z : Nat} (h : (x, y, z) ∈ g.binary) (p q r : State) :
    (tag x p r, tag y p q, tag z q r) ∈ (product g).binary :=
  List.mem_flatMap.mpr ⟨(x, y, z), h, List.mem_flatMap.mpr ⟨p, covers p,
    List.mem_flatMap.mpr ⟨q, covers q, List.mem_map.mpr ⟨r, covers r, rfl⟩⟩⟩⟩

private theorem annotate {x : Nat} {w : Chars} (d : g.Derives x w) (p : State) :
    (product g).Derives (tag x p (run p w)) w := by
  induction d generalizing p with
  | leaf rule => exact .leaf (terminal rule p)
  | @branch x y z u v rule left right ih₁ ih₂ =>
    rw [run_append]
    exact .branch (binary rule p (run p u) _) (ih₁ p) (ih₂ (run p u))

private theorem project {x : Nat} {w : Chars} (d : (product g).Derives x w) :
    ∃ y p, x = tag y p (run p w) ∧ g.Derives y w := by
  induction d with
  | leaf rule =>
    obtain ⟨⟨x, t⟩, original, annotated⟩ := List.mem_flatMap.mp rule
    obtain ⟨p, _, eq⟩ := List.mem_map.mp annotated
    cases eq
    exact ⟨x, p, rfl, .leaf original⟩
  | @branch a b c u v rule _ _ ih₁ ih₂ =>
    obtain ⟨⟨x, y, z⟩, original, annotated⟩ := List.mem_flatMap.mp rule
    obtain ⟨p, _, rest⟩ := List.mem_flatMap.mp annotated
    obtain ⟨q, _, rest'⟩ := List.mem_flatMap.mp rest
    obtain ⟨r, _, eq⟩ := List.mem_map.mp rest'
    cases eq
    obtain ⟨_, _, e₁, d₁⟩ := ih₁
    obtain ⟨_, _, e₂, d₂⟩ := ih₂
    obtain ⟨rfl, rfl, rfl⟩ := tag_inj e₁
    obtain ⟨rfl, rfl, rfl⟩ := tag_inj e₂
    exact ⟨_, _, by rw [run_append], .branch original d₁ d₂⟩

theorem product_iff (g : CNF Char) (w : Chars) :
    (product g).Generates w ↔ g.Generates w ∧ run start w = done := by
  constructor
  · rintro (d | ⟨impossible, _⟩)
    · obtain ⟨y, p, eq, tree⟩ := project d
      obtain ⟨rfl, rfl, ok⟩ := tag_inj eq
      exact ⟨.inl tree, ok.symm⟩
    · contradiction
  · rintro ⟨tree | ⟨_, rfl⟩, ok⟩
    · left
      simpa [ok] using annotate tree start
    · contradiction

end FenceDFA

theorem cnf_restrict (g : CNF Char) :
    Pumping (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) := by
  have eq : (FenceDFA.product g).Generates =
      (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) := by
    funext w
    exact propext ((FenceDFA.product_iff g w).trans (and_congr_right fun _ => FenceDFA.accepts_iff w))
  rw [← eq]
  exact CNF.pumping _

end CM
