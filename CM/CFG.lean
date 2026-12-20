import CM.Pumping

/-!
The pumping lemma directly for finite context-free grammars, without
a normal-form hypothesis. Each right-hand side is an arbitrary list
of nonterminals (left summand) and terminals (right summand). Empty,
unit, mixed, and recursive productions are all permitted.
-/
namespace CM

structure CFG (α : Type) where
  start : Nat
  rules : List (Nat × List (Nat ⊕ α))

namespace CFG
variable {α : Type} (g : CFG α)

mutual
  inductive Derives : Nat → List α → Prop where
    | rule {x rhs w} (mem : (x, rhs) ∈ g.rules) (children : Expands rhs w) :
        Derives x w
  inductive Expands : List (Nat ⊕ α) → List α → Prop where
    | nil : Expands [] []
    | terminal {a rhs w} (rest : Expands rhs w) : Expands (.inr a :: rhs) (a :: w)
    | variable {x rhs u w} (child : Derives x u) (rest : Expands rhs w) :
        Expands (.inl x :: rhs) (u ++ w)
end

def Generates (w : List α) : Prop := g.Derives g.start w

/-- Variables in any finite parse tree occur on the left of a rule. -/
def names : List Nat := g.rules.map Prod.fst

/-- Branching factor, bounded below by two even for unary grammars. -/
def arity : Nat :=
  g.rules.foldr (fun r k => max r.2.length k) 2

private def Context (x y : Nat) (a e : List α) : Prop :=
  ∀ u, g.Derives y u → g.Derives x (a ++ u ++ e)

/-- Skip chains of unary or nullable siblings until the selected subtree
    has strictly fewer leaves than its ancestor. -/
private def Descent (t x : Nat) (w : List α) : Prop :=
  t * g.arity < w.length →
    ∃ y a u e, w = a ++ u ++ e ∧ g.Derives y u ∧ g.Context x y a e ∧
      0 < (a ++ e).length ∧ t < u.length ∧ u.length < w.length

/-- A forest larger than its number of roots times t has a variable
    root with more than t leaves. A terminal contributes just one. -/
private def Heavy (t : Nat) (rhs : List (Nat ⊕ α)) (w : List α) : Prop :=
  t * rhs.length < w.length →
    ∃ y a u e, w = a ++ u ++ e ∧ g.Derives y u ∧
      (∀ v, g.Derives y v → g.Expands rhs (a ++ v ++ e)) ∧
      t < u.length ∧ g.Descent t y u

variable {g} {x y : Nat} {l r u w : List α} {p : Nat}

private theorem root_mem (tree : g.Derives x w) : x ∈ g.names := by
  cases tree with
  | rule mem _ => exact List.mem_map.mpr ⟨_, mem, rfl⟩

private theorem arity_pos (g : CFG α) : 0 < g.arity := by
  unfold arity
  induction g.rules with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldr_cons]
    exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)

private theorem arity_bound {rhs : List (Nat ⊕ α)} (h : (x, rhs) ∈ g.rules) :
    rhs.length ≤ g.arity := by
  unfold arity
  generalize g.rules = rs at h ⊢
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with e | mem
    · subst r; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

private theorem descend (tree : g.Derives x w) (t : Nat) (pos : 0 < t) :
    g.Descent t x w := by
  induction tree using Derives.rec (motive_2 := fun rhs w _ => g.Heavy t rhs w) with
  | @rule x rhs w mem _ forest =>
    intro long
    have h := Nat.mul_le_mul_left t (arity_bound mem)
    obtain ⟨y, a, u, e, eq, d, restore, larger, below⟩ :=
      forest (Nat.lt_of_le_of_lt h long)
    have ctx : g.Context x y a e := fun _ dv => .rule mem (restore _ dv)
    by_cases nz : 0 < (a ++ e).length
    · refine ⟨y, a, u, e, eq, d, ctx, nz, larger, ?_⟩
      rw [eq]
      simp only [List.length_append] at nz ⊢
      omega
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp
        (List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos nz))
      simp only [List.nil_append, List.append_nil] at eq
      subst w
      obtain ⟨z, l, v, r, eq, tree, sub, nz, big, short⟩ := below long
      refine ⟨z, l, v, r, eq, tree, ?_, nz, big, short⟩
      intro s ds
      simpa using ctx _ (sub _ ds)
  | nil => intro h; simp at h
  | @terminal a rhs w _ forest =>
    intro long
    simp only [List.length_cons, Nat.mul_succ] at long
    obtain ⟨y, l, u, r, rfl, d, restore, big, below⟩ := forest (by omega)
    refine ⟨y, a :: l, u, r, rfl, d, ?_, big, below⟩
    intro v dv
    exact .terminal (restore _ dv)
  | @«variable» x rhs u w child rest below forest =>
    intro long
    by_cases heavy : t < u.length
    · refine ⟨x, [], u, w, rfl, child, ?_, heavy, below⟩
      intro v dv
      exact .variable dv rest
    · simp only [List.length_cons, List.length_append, Nat.mul_succ] at long
      obtain ⟨y, l, s, r, rfl, d, restore, big, sub⟩ := forest (by omega)
      refine ⟨y, u ++ l, s, r, by simp [List.append_assoc], d, ?_, big, sub⟩
      intro v dv
      simpa only [List.append_assoc] using Expands.variable child (restore _ dv)

variable (g) in
private def PumpWord (x : Nat) (w : List α) (p : Nat) : Prop :=
  ∃ a b c d e : List α, w = a ++ b ++ c ++ d ++ e ∧
    (b ++ c ++ d).length ≤ p ∧ 0 < (b ++ d).length ∧
    ∀ i : Nat, g.Derives x
      (a ++ (List.replicate i b).flatten ++ c ++ (List.replicate i d).flatten ++ e)

variable (g) in
private def Missing (x : Nat) (w : List α) (allowed : List Nat) : Prop :=
  ∃ y a u e, y ∉ allowed ∧ w = a ++ u ++ e ∧ g.Derives y u ∧ g.Context x y a e

private theorem liftPump (ctx : g.Context x y l r) (pump : g.PumpWord y u p) :
    g.PumpWord x (l ++ u ++ r) p := by
  obtain ⟨a, b, c, d, e, rfl, bound, pos, all⟩ := pump
  refine ⟨l ++ a, b, c, d, e ++ r, by simp [List.append_assoc], bound, pos, ?_⟩
  intro i
  simpa only [List.append_assoc] using ctx _ (all i)

private theorem pumpLoop (ctx : g.Context x x l r) (tree : g.Derives x u)
    (bound : (l ++ u ++ r).length ≤ p) (pos : 0 < (l ++ r).length) :
    g.PumpWord x (l ++ u ++ r) p := by
  refine ⟨[], l, u, r, [], by simp, bound, pos, ?_⟩
  intro i
  simp only [List.nil_append, List.append_nil]
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [List.replicate_succ (a := l), List.replicate_succ' (a := r)]
    simpa only [List.flatten_cons, List.flatten_append, List.flatten_nil,
      List.append_nil, List.append_assoc] using ctx _ ih

/-- Erase the root name from the budget before descending. Encountering
    that name farther down the branch creates a nonempty pumpable context. -/
private theorem locate {x : Nat} {w : List α} (tree : g.Derives x w) (allowed : List Nat)
    (big : g.arity ^ allowed.length < w.length) (small : w.length ≤ p) :
    g.Missing x w allowed ∨ g.PumpWord x w p := by
  by_cases hx : x ∈ allowed
  · have hxpos := List.length_pos_of_mem hx
    have pow : g.arity ^ allowed.length = g.arity ^ (allowed.erase x).length * g.arity := by
      rw [List.length_erase_of_mem hx, ← Nat.pow_succ]
      congr 1
      omega
    rw [pow] at big
    obtain ⟨y, l, u, r, eq, d, ctx, more, big', lt⟩ :=
      descend tree _ (Nat.pow_pos (arity_pos g)) big
    rcases locate d (allowed.erase x) big' (by omega : u.length ≤ p) with missing | pumped
    · obtain ⟨z, a, v, e, absent, sub, dv, down⟩ := missing
      have eq' : w = (l ++ a) ++ v ++ (e ++ r) := by rw [eq, sub]; simp [List.append_assoc]
      have ctx' : g.Context x z (l ++ a) (e ++ r) := by
        intro s ds
        simpa only [List.append_assoc] using ctx _ (down _ ds)
      by_cases h : z = x
      · subst z
        right
        rw [eq'] at small ⊢
        apply pumpLoop ctx' dv small
        simp only [List.length_append] at more ⊢
        omega
      · exact .inl ⟨z, _, _, _, fun hz => absent ((List.mem_erase_of_ne h).mpr hz),
                     eq', dv, ctx'⟩
    · right
      rw [eq]
      exact liftPump ctx pumped
  · exact .inl ⟨x, [], w, [], hx, by simp, tree, fun s hs => by simpa using hs⟩
termination_by allowed.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  omega

/-- The outer descent restricts the entire pumpable window to a fixed
    bound, independent of the parse tree and input. -/
private theorem shrink {x : Nat} {w : List α} (tree : g.Derives x w)
    (big : g.arity ^ g.names.length < w.length) :
    g.PumpWord x w (g.arity ^ g.names.length * g.arity + 1) := by
  by_cases small : w.length ≤ g.arity ^ g.names.length * g.arity + 1
  · rcases locate tree g.names big small with missing | pumped
    · obtain ⟨_, _, _, _, missing, _, d, _⟩ := missing
      exact False.elim (missing (root_mem d))
    · exact pumped
  · have pos : 0 < g.arity ^ g.names.length := Nat.pow_pos (arity_pos g)
    obtain ⟨y, l, u, r, eq, d, ctx, _, larger, lt⟩ := descend tree _ pos (by omega)
    have pumped := shrink d larger
    rw [eq]
    exact liftPump ctx pumped
termination_by w.length

theorem pumping (g : CFG α) : Pumping g.Generates := by
  refine ⟨g.arity ^ g.names.length * g.arity + 1, Nat.succ_pos _, ?_⟩
  intro w tree long
  have h := Nat.mul_le_mul_left (g.arity ^ g.names.length) (arity_pos g)
  have h' : g.arity ^ g.names.length ≤ g.arity ^ g.names.length * g.arity := by
    simpa using h
  exact shrink tree (Nat.lt_of_le_of_lt h' long)

end CFG
end CM
