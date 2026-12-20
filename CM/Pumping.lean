import Std

/-! The pumping lemma for arbitrary finite grammars in Chomsky normal
form. Nonterminal names are natural numbers. Only names occurring in the
finite rule tables matter. The optional empty word is handled at the
language boundary, corresponding to a fresh start symbol. -/
namespace CM

def Pumping {α : Type} (L : List α → Prop) : Prop :=
  ∃ p : Nat, 0 < p ∧ ∀ w, L w → p ≤ w.length →
    ∃ a b c d e : List α, w = a ++ b ++ c ++ d ++ e ∧
      (b ++ c ++ d).length ≤ p ∧ 0 < (b ++ d).length ∧
      ∀ i : Nat, L (a ++ (List.replicate i b).flatten ++ c ++ (List.replicate i d).flatten ++ e)

structure CNF (α : Type) where
  start : Nat
  terminal : List (Nat × α)
  binary : List (Nat × Nat × Nat)
  epsilon : Bool := false

namespace CNF
variable {α : Type} (g : CNF α)

inductive Derives : Nat → List α → Prop where
  | leaf {x t} (rule : (x, t) ∈ g.terminal) : Derives x [t]
  | branch {x y z l r} (rule : (x, y, z) ∈ g.binary) (left : Derives y l)
      (right : Derives z r) : Derives x (l ++ r)

def Generates (w : List α) : Prop :=
  g.Derives g.start w ∨ (g.epsilon = true ∧ w = [])

/-- A list covering every nonterminal which can root a parse tree.
    Duplicate names only increase the pumping bound. -/
def names : List Nat := g.terminal.map Prod.fst ++ g.binary.map Prod.fst

private def Context (x y : Nat) (a e : List α) : Prop :=
  ∀ u, g.Derives y u → g.Derives x (a ++ u ++ e)

private def PumpWord (x : Nat) (w : List α) (p : Nat) : Prop :=
  ∃ a b c d e : List α, w = a ++ b ++ c ++ d ++ e ∧
    (b ++ c ++ d).length ≤ p ∧ 0 < (b ++ d).length ∧
    ∀ i : Nat, g.Derives x
      (a ++ (List.replicate i b).flatten ++ c ++ (List.replicate i d).flatten ++ e)

private def Missing (x : Nat) (w : List α) (allowed : List Nat) : Prop :=
  ∃ y a u e, y ∉ allowed ∧ w = a ++ u ++ e ∧ g.Derives y u ∧ g.Context x y a e

variable {g} {x y z : Nat} {l r u w : List α} {p : Nat}

private theorem root_mem (tree : g.Derives x w) : x ∈ g.names := by
  cases tree with
  | leaf rule =>
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, rule, rfl⟩))
  | branch rule _ _ =>
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, rule, rfl⟩))

private theorem nonempty (tree : g.Derives x w) : 0 < w.length := by
  induction tree with
  | leaf => simp
  | branch _ _ _ ih _ => simp [List.length_append]; omega

/-- Descend through a child accounting for at least half the leaves.
    Its sibling contributes at least one terminal to the context. -/
private theorem child (tree : g.Derives x w) (long : 1 < w.length) :
    ∃ y a u e, w = a ++ u ++ e ∧ g.Derives y u ∧ g.Context x y a e ∧
      0 < (a ++ e).length ∧ w.length ≤ 2 * u.length ∧ u.length < w.length := by
  cases tree with
  | leaf => simp at long
  | @branch _ y z s t rule left right =>
    have h₁ := nonempty left
    have h₂ := nonempty right
    by_cases h : s.length ≥ t.length
    · refine ⟨y, [], s, t, by simp, left, ?_, ?_, ?_, ?_⟩
      · intro u hu
        simpa using Derives.branch rule hu right
      · simpa using h₂
      all_goals simp only [List.length_append]; omega
    · refine ⟨z, s, t, [], by simp, right, ?_, ?_, ?_, ?_⟩
      · intro u hu
        simpa using Derives.branch rule left hu
      · simpa using h₁
      all_goals simp only [List.length_append]; omega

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

/-- In a subtree with at least `2 ^ allowed.length` leaves, the long
    branch either visits an unlisted name or repeats a variable. -/
private theorem locate {x : Nat} {w : List α} (tree : g.Derives x w) (allowed : List Nat)
    (big : 2 ^ allowed.length ≤ w.length) (small : w.length ≤ p) :
    g.Missing x w allowed ∨ g.PumpWord x w p := by
  by_cases hx : x ∈ allowed
  · have hxpos := List.length_pos_of_mem hx
    have pow : 2 ^ allowed.length = 2 ^ (allowed.erase x).length * 2 := by
      rw [List.length_erase_of_mem hx, ← Nat.pow_succ]
      congr 1
      omega
    have pos : 0 < 2 ^ (allowed.erase x).length := Nat.pow_pos (by decide)
    obtain ⟨y, l, u, r, eq, d, ctx, more, half, lt⟩ := child tree (by omega)
    have big' : 2 ^ (allowed.erase x).length ≤ u.length := by omega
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

/-- Stop at the first subtree on this branch whose length is at most
    twice the threshold. This bounds the entire pumped region. -/
private theorem shrink {x : Nat} {w : List α} (tree : g.Derives x w) (big : 2 ^ g.names.length ≤ w.length) :
    g.PumpWord x w (2 ^ g.names.length * 2) := by
  by_cases small : w.length ≤ 2 ^ g.names.length * 2
  · rcases locate tree g.names big small with missing | pumped
    · obtain ⟨_, _, _, _, missing, _, d, _⟩ := missing
      exact False.elim (missing (root_mem d))
    · exact pumped
  · have pos : 0 < 2 ^ g.names.length := Nat.pow_pos (by decide)
    obtain ⟨y, l, u, r, eq, d, ctx, _, half, lt⟩ := child tree (by omega)
    have pumped := shrink d (by omega)
    rw [eq]
    exact liftPump ctx pumped
termination_by w.length

theorem pumping (g : CNF α) : Pumping g.Generates := by
  have pos : 0 < 2 ^ g.names.length := Nat.pow_pos (by decide)
  refine ⟨2 ^ g.names.length * 2, by omega, ?_⟩
  intro w member long
  rcases member with tree | ⟨_, rfl⟩
  · obtain ⟨a, b, c, d, e, eq, bound, more, pumps⟩ := shrink tree (by omega)
    exact ⟨a, b, c, d, e, eq, bound, more, fun i => .inl (pumps i)⟩
  · simp at long
    omega

end CNF
end CM
