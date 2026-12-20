import CM.FenceGrammar

/-!
## A strict context-sensitive grammar for the fenced-code query

The target is the source language `FenceSlice`, not the graph of a renderer.
For an opening length n, the middle run of length m must fail to close, and
the last run of length k must close. Thus 3 ≤ n, m < n and n ≤ k.
-/

namespace CM.Contextual
open TypeOne

inductive NT where
  | start | seed | carry | pivot | middle | wait | cross | lock | emit
  deriving Repr, DecidableEq

private abbrev Sym := NT ⊕ Char
private abbrev Word := Form NT Char
private abbrev Prod := Production NT Char
private def S : Sym := .inl .start
private def I : Sym := .inl .seed
private def C : Sym := .inl .carry
private def E : Sym := .inl .pivot
private def X : Sym := .inl .middle
private def D : Sym := .inl .wait
private def F : Sym := .inl .cross
private def J : Sym := .inl .lock
private def H : Sym := .inl .emit
private def T : Sym := .inr '~'
private def L : Sym := .inr '\n'
private def Z : Word := [L, .inr 'x', L]
private def run (n : Nat) : Word := List.replicate n T
private def mid (n : Nat) : Word := List.replicate n X
private def form (n m k : Nat) : Word := run n ++ [I] ++ mid m ++ [E] ++ run k ++ Z
private def startAt (m : Nat) : Prod := ([S], form 3 m 3)

/-- Each rule changes only one nonterminal, retaining its context. The
unrestricted swap CX → XC is replaced by CX → DX → DF → XF → XC.
At the pivot CE → JE → JH → EH → ET, where T denotes a literal tilde. -/
def grammar : Grammar NT Char where
  start := .start
  rules := [startAt 0, startAt 1, startAt 2,
            ([I], [T,I,C]), ([I], [T,I,X,C]), ([I], [L]),
            ([C,X], [D,X]), ([D,X], [D,F]), ([D,F], [X,F]), ([X,F], [X,C]),
            ([C,E], [J,E]), ([J,E], [J,H]), ([J,H], [E,H]), ([E,H], [E,T]),
            ([X], [T]), ([E], [E,T]), ([E], [L])]
  checked := by decide

/-- The stricter syntactic condition αAβ → αγβ with a nonempty γ. -/
def IsContextual {N T : Type} (r : Production N T) : Prop :=
  ∃ (u v : Form N T) (a : N) (c : N ⊕ T) (cs : Form N T),
    r = (u ++ [.inl a] ++ v, u ++ (c :: cs) ++ v)

theorem strict : ∀ r ∈ grammar.rules, IsContextual r := by
  intro r hr
  simp only [grammar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[], [], .start, T, [T,T,I,E,T,T,T] ++ Z, rfl⟩
  · exact ⟨[], [], .start, T, [T,T,I,X,E,T,T,T] ++ Z, rfl⟩
  · exact ⟨[], [], .start, T, [T,T,I,X,X,E,T,T,T] ++ Z, rfl⟩
  · exact ⟨[], [], .seed, T, [I,C], rfl⟩
  · exact ⟨[], [], .seed, T, [I,X,C], rfl⟩
  · exact ⟨[], [], .seed, L, [], rfl⟩
  · exact ⟨[], [X], .carry, D, [], rfl⟩
  · exact ⟨[D], [], .middle, F, [], rfl⟩
  · exact ⟨[], [F], .wait, X, [], rfl⟩
  · exact ⟨[X], [], .cross, C, [], rfl⟩
  · exact ⟨[], [E], .carry, J, [], rfl⟩
  · exact ⟨[J], [], .pivot, H, [], rfl⟩
  · exact ⟨[], [H], .lock, E, [], rfl⟩
  · exact ⟨[E], [], .emit, T, [], rfl⟩
  · exact ⟨[], [], .middle, T, [], rfl⟩
  · exact ⟨[], [], .pivot, E, [T], rfl⟩
  · exact ⟨[], [], .pivot, L, [], rfl⟩

private theorem one (p q : Word) (r : Prod) (mem : r ∈ grammar.rules) :
    grammar.Steps (p ++ r.1 ++ q) (p ++ r.2 ++ q) :=
  .snoc .refl (.replace p q mem)

private theorem run_front (n : Nat) : run (n + 1) = T :: run n :=
  List.replicate_succ ..

private theorem run_sum (n m : Nat) : run (n + m) = run n ++ run m := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run_front, run_front n, ih, List.cons_append]

private theorem run_back (n : Nat) : run (n + 1) = run n ++ [T] := by
  exact run_sum n 1

private theorem mid_front (n : Nat) : mid (n + 1) = X :: mid n :=
  List.replicate_succ ..

private theorem mid_sum (n m : Nat) : mid (n + m) = mid n ++ mid m := by
  induction n with
  | zero => simp [mid]
  | succ n ih => rw [Nat.succ_add, mid_front, mid_front n, ih, List.cons_append]

private theorem carry_all (m : Nat) :
    grammar.Steps ([C] ++ mid m ++ [E]) (mid m ++ [E,T]) := by
  induction m with
  | zero =>
    exact grammar.chain (one [] [] ([C,E], [J,E]) (by simp [grammar]))
      (grammar.chain (one [] [] ([J,E], [J,H]) (by simp [grammar]))
        (grammar.chain (one [] [] ([J,H], [E,H]) (by simp [grammar]))
          (one [] [] ([E,H], [E,T]) (by simp [grammar]))))
  | succ m ih =>
    rw [mid_front]
    let q := mid m ++ [E]
    have h₁ := grammar.chain (one [] q ([C,X], [D,X]) (by simp [grammar]))
      (grammar.chain (one [] q ([D,X], [D,F]) (by simp [grammar]))
        (grammar.chain (one [] q ([D,F], [X,F]) (by simp [grammar]))
          (one [] q ([X,F], [X,C]) (by simp [grammar]))))
    have h₂ := grammar.surround [X] [] ih
    exact grammar.chain h₁ (by simpa [q] using h₂)

private theorem emit_all (m : Nat) : grammar.Steps (mid m) (run m) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    rw [mid_front, run_front]
    have h := one [] (mid m) ([X], [T]) (by simp [grammar])
    exact grammar.chain h (by simpa using grammar.surround [T] [] ih)

private theorem base (m : Nat) (hm : m < 3) :
    grammar.Steps [S] (form 3 m 3) := by
  have mem : startAt m ∈ grammar.rules := by
    have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [grammar]
  simpa [startAt] using one [] [] _ mem

private theorem grow (n m : Nat) (h : grammar.Steps [S] (form n m n))
    (t : Nat) (ht : t ≤ 1) :
    grammar.Steps [S] (form (n+1) (t+m) (n+1)) := by
  have mem : ([I], [T,I] ++ mid t ++ [C]) ∈ grammar.rules := by
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl|rfl <;> simp [grammar, mid]
  have h₁ := one (run n) (mid m ++ [E] ++ run n ++ Z) _ mem
  have h₂ := grammar.surround (run n ++ [T,I] ++ mid t) (run n ++ Z) (carry_all m)
  have hr : mid (t + m) = mid t ++ mid m := mid_sum ..
  have ha := run_back n
  have hb := run_front n
  unfold form at h ⊢
  rw [hr]
  conv => rhs; lhs; lhs; lhs; lhs; lhs; rw [ha]
  rw [hb]
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h h₁ h₂ ⊢
  exact grammar.chain (grammar.chain h h₁) h₂

private theorem generate (n m : Nat) (hn : 3 ≤ n) (hm : m < n) :
    grammar.Steps [S] (form n m n) := by
  induction hn generalizing m with
  | refl => exact base m hm
  | @step n hn ih =>
    change 3 ≤ n at hn
    cases m with
    | zero => exact grow n 0 (ih 0 (by omega)) 0 (by decide)
    | succ m =>
      rw [Nat.add_comm m 1]
      exact grow n m (ih m (by omega)) 1 (by decide)

private theorem extend (n m k : Nat) (hn : 3 ≤ n) (hm : m < n) (hk : n ≤ k) :
    grammar.Steps [S] (form n m k) := by
  induction hk with
  | refl => exact generate n m hn hm
  | @step k _ ih =>
    have h := one (run n ++ [I] ++ mid m) (run k ++ Z) ([E], [E,T]) (by simp [grammar])
    unfold form at ih ⊢
    rw [run_front]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h ih ⊢
    exact grammar.chain ih h

theorem complete {w : Chars} (h : FenceSlice w) : grammar.Generates w := by
  obtain ⟨n,m,k,rfl,hn,hm,hk⟩ := h
  have h₀ := extend n m k hn hm hk
  have h₁ := one (run n) (mid m ++ [E] ++ run k ++ Z) ([I], [L]) (by simp [grammar])
  have h₂ := one (run n ++ [L] ++ mid m) (run k ++ Z) ([E], [L]) (by simp [grammar])
  have h₃ := grammar.surround (run n ++ [L]) ([L] ++ run k ++ Z) (emit_all m)
  simp only [form, List.cons_append, List.nil_append, List.append_assoc] at h₀ h₁ h₂ h₃
  simpa [Grammar.Generates, sample, ticks, run, S, T, Z, L, List.append_assoc,
    grammar] using grammar.chain (grammar.chain (grammar.chain h₀ h₁) h₂) h₃

/- Invariant for arbitrary derivation orders. Reading left-to-right, pending
carries count as future closing tildes. Thus m < n ≤ k continues to hold
before the carries have actually moved, even if the pivot is released early. -/

private inductive Phase where
  | first | middle | last | beforeX | afterX | done | afterD | afterJ

private structure Counts where
  n : Nat
  m : Nat
  k : Nat
  deriving Repr

private def add (u v : Counts) : Counts := ⟨u.n + v.n, u.m + v.m, u.k + v.k⟩

private def advance : Phase → Sym → Option (Phase × Counts)
  | .first, .inr '~' => some (.first, ⟨1,0,0⟩)
  | .first, .inl .seed | .first, .inr '\n' => some (.middle, ⟨0,0,0⟩)
  | .middle, .inl .wait => some (.afterD, ⟨0,0,1⟩)
  | .middle, .inl .lock => some (.afterJ, ⟨0,0,1⟩)
  | .afterD, .inl .middle | .afterD, .inr '~' | .afterD, .inl .cross =>
    some (.middle, ⟨0,1,0⟩)
  | .afterJ, .inl .pivot | .afterJ, .inr '\n' | .afterJ, .inl .emit =>
    some (.last, ⟨0,0,0⟩)
  | .middle, .inl .middle | .middle, .inr '~' => some (.middle, ⟨0,1,0⟩)
  | .middle, .inl .cross | .middle, .inl .carry => some (.middle, ⟨0,0,1⟩)
  | .middle, .inl .pivot | .middle, .inr '\n' => some (.last, ⟨0,0,0⟩)
  | .last, .inl .emit | .last, .inr '~' => some (.last, ⟨0,0,1⟩)
  | .last, .inr '\n' => some (.beforeX, ⟨0,0,0⟩)
  | .beforeX, .inr 'x' => some (.afterX, ⟨0,0,0⟩)
  | .afterX, .inr '\n' => some (.done, ⟨0,0,0⟩)
  | _, _ => none

private def scan (p : Phase) : Word → Option Counts
  | [] => match p with | .done => some ⟨0,0,0⟩ | _ => none
  | a :: w => match advance p a with
    | none => none
    | some (s, d) => (scan s w).map (add d)

/-- The opening length, the excess of the opening over the middle, and the
excess of the closing over the opening are all nondecreasing. -/
private def rel : Option Counts → Option Counts → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y =>
    x.n ≤ y.n ∧ y.m + x.n ≤ x.m + y.n ∧ x.k + y.n ≤ y.k + x.n

private theorem rel_refl (v : Option Counts) : rel v v := by
  cases v <;> simp [rel]

private theorem rel_map (d : Counts) {v w : Option Counts} (h : rel v w) :
    rel (v.map (add d)) (w.map (add d)) := by
  cases v <;> cases w <;> simp [rel, add] at h ⊢ <;> omega

set_option maxHeartbeats 1000000 in
private theorem local_rel {l r : Word} (mem : (l,r) ∈ grammar.rules) (p : Phase) (q : Word) :
    rel (scan p (l ++ q)) (scan p (r ++ q)) := by
  simp only [grammar, List.mem_cons, List.not_mem_nil, or_false,
    startAt, Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl, rfl⟩ <;> cases p
  all_goals first | exact True.intro | exact rel_refl _ | skip
  all_goals
    simp only [List.cons_append, List.nil_append, T, I, E, C, L, X, D, F, J, H, scan, advance,
      Option.map_map, Function.comp_def]
    first
      | cases scan .middle q <;> simp [rel, add] <;> omega
      | cases scan .last q <;> simp [rel, add] <;> omega

private theorem context_rel {l r : Word} (mem : (l,r) ∈ grammar.rules)
    (a b : Word) (p : Phase) :
    rel (scan p (a ++ l ++ b)) (scan p (a ++ r ++ b)) := by
  induction a generalizing p with
  | nil => exact local_rel mem p b
  | cons x a ih =>
    simp only [List.cons_append, scan]
    cases advance p x with
    | none => exact True.intro
    | some t =>
      obtain ⟨u, d⟩ := t
      exact rel_map d (ih u)

private def proper (w : Word) : Prop :=
  ∃ c, scan .first w = some c ∧ 3 ≤ c.n ∧ c.m < c.n ∧ c.n ≤ c.k

private theorem preserve {u v : Word} (h : proper u) (s : grammar.Step u v) :
    proper v := by
  obtain ⟨c, hs, h₁, h₂, h₃⟩ := h
  cases s with
  | @replace a b l r mem =>
    have hr := context_rel mem a b .first
    rw [hs] at hr
    unfold proper
    generalize scan .first (a ++ r ++ b) = z at hr ⊢
    cases z with
    | none => contradiction
    | some d =>
      refine ⟨d, rfl, ?_⟩
      simp only [rel] at hr
      omega

private theorem initial {v : Word} (s : grammar.Step [S] v) : proper v := by
  generalize he : [S] = u at s
  cases s with
  | @replace a b l r mem =>
    have h : l ≠ [] := by
      have hh := List.all_eq_true.mp grammar.checked _ mem
      intro h
      simp [h] at hh
    cases l with
    | nil => contradiction
    | cons y ys =>
      have len := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
      have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
      have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
      subst a b ys
      simp at he
      subst y
      simp only [grammar, List.mem_cons, List.not_mem_nil, or_false,
        startAt, Prod.mk.injEq] at mem
      rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · rw [h.2]
        exact ⟨⟨3,0,3⟩, rfl, by decide, by decide, by decide⟩
      · rw [h.2]
        exact ⟨⟨3,1,3⟩, rfl, by decide, by decide, by decide⟩
      · rw [h.2]
        exact ⟨⟨3,2,3⟩, rfl, by decide, by decide, by decide⟩
      all_goals simp [I, S, E, C, X, D, F, J, H] at h

private def spells (s : Phase) (c : Counts) (w : Chars) : Prop :=
  match s with
  | .first => w = sample c.n c.m c.k
  | .middle | .afterD | .afterJ => c.n = 0 ∧ w = ticks c.m ++ ['\n'] ++ ticks c.k ++ ['\n','x','\n']
  | .last => c.n = 0 ∧ c.m = 0 ∧ w = ticks c.k ++ ['\n','x','\n']
  | .beforeX => c.n = 0 ∧ c.m = 0 ∧ c.k = 0 ∧ w = ['x','\n']
  | .afterX => c.n = 0 ∧ c.m = 0 ∧ c.k = 0 ∧ w = ['\n']
  | .done => c.n = 0 ∧ c.m = 0 ∧ c.k = 0 ∧ w = []

private theorem spells_step {s t : Phase} {a : Char} {d c : Counts} {w : Chars}
    (h : advance s (.inr a) = some (t,d)) (hw : spells t c w) :
    spells s (add d c) (a :: w) := by
  cases s <;> unfold advance at h <;> split at h <;> try contradiction
  all_goals
    cases h
    simp only [spells] at hw
    simp_all [spells, add, sample, ticks, Nat.one_add, List.replicate_succ]

private theorem read_spelling (w : Chars) (s : Phase) (c : Counts)
    (h : scan s (w.map Sum.inr) = some c) : spells s c w := by
  induction w generalizing s c with
  | nil =>
    cases s <;> simp [scan] at h
    subst c
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a w ih =>
    simp only [List.map_cons, scan] at h
    cases ha : advance s (.inr a) with
    | none => simp [ha] at h
    | some z =>
      obtain ⟨t,d⟩ := z
      cases hr : scan t (w.map Sum.inr) with
      | none => simp [ha, hr] at h
      | some e =>
        simp [ha, hr] at h
        subst c
        exact spells_step ha (ih t e hr)

theorem sound {w : Chars} (h : grammar.Generates w) : FenceSlice w := by
  have inv : ∀ {v : Word}, grammar.Steps [S] v → v = [S] ∨ proper v := by
    intro v hv
    induction hv with
    | refl => exact .inl rfl
    | snoc _ hs ih =>
      right
      rcases ih with rfl | hp
      · exact initial hs
      · exact preserve hp hs
  rcases inv h with he | ⟨c, hc, h₁, h₂, h₃⟩
  · cases w <;> simp [S] at he
  · exact ⟨c.n, c.m, c.k, read_spelling w .first c hc, h₁, h₂, h₃⟩

/-- Exact Type-1 upper bound for the fenced-code source query. -/
theorem generates_iff (w : Chars) : grammar.Generates w ↔ FenceSlice w :=
  ⟨sound, complete⟩

theorem equivalent (w : Chars) :
    grammar.Generates w ↔ FenceGrammar.grammar.Generates w :=
  (generates_iff w).trans (FenceGrammar.generates_iff w).symm

example : grammar.Generates (sample 4 3 6) := complete ⟨4,3,6,rfl,by decide,by decide,by decide⟩

end CM.Contextual
