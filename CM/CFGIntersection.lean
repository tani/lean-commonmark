import CM.CFG
import CM.Intersection

/-!
Intersect an arbitrary finite context-free grammar with the automaton for
the fenced-document family. An annotation on a nonterminal records the two
states bounding its yield. Empty right-hand sides keep the same state and
terminals determine the next state. No normal form is assumed.
-/
namespace CM
namespace FenceDFA.CFGProduct
open State

private def allStates : List State :=
  [start, one, two, first, second, third, wantX, wantLF, done, dead]

private theorem hasState (q : State) : q ∈ allStates := by
  cases q <;> decide

abbrev Form := List (Nat ⊕ Char)

/-- All possible annotated right-hand sides, paired with the final state. -/
def paths (p : State) : Form → List (Form × State)
  | [] => [([], p)]
  | .inr a :: zs =>
    (paths (step p a) zs).map fun (v, q) => (Sum.inr a :: v, q)
  | .inl x :: zs =>
    allStates.flatMap fun r =>
      (paths r zs).map fun (v, q) => (Sum.inl (tag x p r) :: v, q)

def product (g : CFG Char) : CFG Char where
  start := tag g.start start done
  rules := g.rules.flatMap fun (x, rhs) =>
    allStates.flatMap fun p =>
      (paths p rhs).map fun (v, q) => (tag x p q, v)

variable {g : CFG Char}

private theorem annotate {x : Nat} {w : Chars} (d : g.Derives x w) :
    ∀ p, (product g).Derives (tag x p (run p w)) w := by
  refine CFG.Derives.rec
    (motive_1 := fun y u _ => ∀ p, (product g).Derives (tag y p (run p u)) u)
    (motive_2 := fun rhs u _ => ∀ p, ∃ v, (v, run p u) ∈ paths p rhs ∧
      (product g).Expands v u) ?_ ?_ ?_ ?_ d
  · intro x rhs w member _ ih p
    obtain ⟨v, path, expansion⟩ := ih p
    exact .rule (List.mem_flatMap.mpr ⟨(x, rhs), member,
      List.mem_flatMap.mpr ⟨p, hasState p,
      List.mem_map.mpr ⟨(v, run p w), path, rfl⟩⟩⟩) expansion
  · intro p
    exact ⟨[], List.mem_cons_self, .nil⟩
  · intro a rhs w _ ih p
    obtain ⟨v, path, expansion⟩ := ih (step p a)
    refine ⟨.inr a :: v, ?_, .terminal expansion⟩
    rw [paths]
    exact List.mem_map.mpr ⟨(v, run (step p a) w), path, rfl⟩
  · intro x rhs u w _ _ ih₁ ih₂ p
    obtain ⟨v, path, expansion⟩ := ih₂ (run p u)
    refine ⟨_, ?_, .variable (ih₁ p) expansion⟩
    rw [paths, run_append]
    exact List.mem_flatMap.mpr ⟨run p u, hasState _,
      List.mem_map.mpr ⟨(v, run (run p u) w), path, rfl⟩⟩

private theorem project {x : Nat} {w : Chars} (d : (product g).Derives x w) :
    ∃ y p, x = tag y p (run p w) ∧ g.Derives y w := by
  refine CFG.Derives.rec
    (motive_1 := fun x w _ => ∃ y p, x = tag y p (run p w) ∧ g.Derives y w)
    (motive_2 := fun v w _ => ∀ p q rhs, (v, q) ∈ paths p rhs →
      q = run p w ∧ g.Expands rhs w) ?_ ?_ ?_ ?_ d
  · intro x rhs w member _ ih
    obtain ⟨⟨y, zs⟩, original, tagged⟩ := List.mem_flatMap.mp member
    obtain ⟨p, _, mapping⟩ := List.mem_flatMap.mp tagged
    obtain ⟨⟨v, q⟩, path, eq⟩ := List.mem_map.mp mapping
    cases eq
    obtain ⟨rfl, expansion⟩ := ih p q zs path
    exact ⟨y, p, rfl, .rule original expansion⟩
  · intro p q rhs path
    match rhs with
    | [] =>
      simp [paths] at path
      exact ⟨path, .nil⟩
    | .inr _ :: _ | .inl _ :: _ => simp [paths] at path
  · intro a v w _ ih p q rhs path
    match rhs with
    | [] | .inl _ :: _ => simp [paths] at path
    | .inr t :: zs =>
      rw [paths] at path
      obtain ⟨⟨v', q'⟩, rest, eq⟩ := List.mem_map.mp path
      cases eq
      obtain ⟨ok, expansion⟩ := ih (step p a) q zs rest
      exact ⟨ok, .terminal expansion⟩
  · intro x v u w _ _ ih₁ ih₂ p q rhs path
    match rhs with
    | [] | .inr _ :: _ => simp [paths] at path
    | .inl y :: zs =>
      rw [paths] at path
      obtain ⟨r, _, mapping⟩ := List.mem_flatMap.mp path
      obtain ⟨⟨v', q'⟩, rest, eq⟩ := List.mem_map.mp mapping
      cases eq
      obtain ⟨z, s, e, child⟩ := ih₁
      obtain ⟨rfl, rfl, rfl⟩ := tag_inj e
      obtain ⟨ok, expansion⟩ := ih₂ _ _ _ rest
      exact ⟨by rw [run_append]; exact ok, .variable child expansion⟩

theorem product_iff (g : CFG Char) (w : Chars) :
    (product g).Generates w ↔ g.Generates w ∧ run start w = done := by
  constructor
  · intro d
    obtain ⟨y, p, eq, tree⟩ := project d
    obtain ⟨rfl, rfl, ok⟩ := tag_inj eq
    exact ⟨tree, ok.symm⟩
  · rintro ⟨d, ok⟩
    simpa [ok] using annotate d start

end FenceDFA.CFGProduct

theorem cfg_restrict (g : CFG Char) :
    Pumping (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) := by
  have eq : (FenceDFA.CFGProduct.product g).Generates =
      (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) := by
    funext w
    exact propext ((FenceDFA.CFGProduct.product_iff g w).trans
      (and_congr_right fun _ => FenceDFA.accepts_iff w))
  rw [← eq]
  exact CFG.pumping _

end CM
