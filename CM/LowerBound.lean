import CM.Contextual
import CM.CFGIntersection
import CM.FenceView
import CM.FenceInput
import CM.Stable
import CM.Grammar
import CM.FenceGrammar
import CM.Intersection
import CM.FencePump

/-!
# A non-context-free inverse image of a regular AST property

Ask only whether the first block is code with exactly one LF in its body.
No input offsets, rendered copy, reference environment or pairs of ASTs are
visible to the observer. The proof follows this query through the executable
grammar and its relational semantics, then intersects with a 10-state DFA.
-/
namespace CM
open BlockGrammar

def singleLine (doc : Document) : Prop :=
  match doc.head? with
  | some (.code _ body) => body.toList.count '\n' = 1
  | _ => False

def OneLineCode (w : Chars) : Prop :=
  ∃ ts, Parses (String.mk w) ts ∧ singleLine ts

private theorem first_instruction (n m k : Nat) (h : 3 ≤ n) :
    ∃ c, instruction (fSource n m k) root (root.beginAt {}) = .advance c ∧
      c.seq.done.reverse.head? = some (.code (fHeader n).info (fBody n m k)) := by
  have v : root.current (fSource n m k) 0 = ⟨fLine n, none⟩ := rfl
  have cur : (root.beginAt {}).pos = 0 := rfl
  have sz : (fSource n m k).size = 4 := rfl
  simp only [instruction, cur, sz, v, fence_opens n h]
  change ∃ c, emitLiteral (.fence (fHeader n)) (fSource n m k) #[] (fLine n)
    (root.beginAt {}) = .advance c ∧ _
  unfold emitLiteral
  exact ⟨_, rfl, congrArg some (literal_content n m k h)⟩

theorem first_code (n m k : Nat) (h : 3 ≤ n) :
    (parse (String.mk (sample n m k))).head? =
      some (.code (fHeader n).info (fBody n m k)) := by
  let src := normalize (String.mk (sample n m k))
  have input : splitSource src = fSource n m k := sample_input n m k
  let result := run (splitSource src) root (src.length + 1) (splitSource src).size (root.beginAt {})
  have fst : result.seq.finish.reverse.head? = some (.code (fHeader n).info (fBody n m k)) := by
    obtain ⟨next, step, saved⟩ := first_instruction n m k h
    unfold result
    rw [input, run, show (fSource n m k).size = 4 from rfl, drive, step]
    exact stable _ _ _ _ next _ saved
  change (result.seq.finish.reverse.map (resolveBlock (inlines result.refs))).head? = _
  rw [List.head?_map, fst, Option.map, resolveBlock]

theorem sample_iff (n m k : Nat) (h : 3 ≤ n) :
    OneLineCode (sample n m k) ↔ m < n ∧ n ≤ k := by
  simp [OneLineCode, parses_iff]
  unfold singleLine
  rw [first_code n m k h]
  have noLF (a : Nat) : (ticks a).count '\n' = 0 := by
    simp [ticks, List.count_eq_zero]
  by_cases u : n ≤ m
  · simp [fBody, u, Nat.not_lt.mpr u]
  · by_cases v : n ≤ k
    · simp [fBody, u, v, payload, noLF, Nat.lt_of_not_ge u]
    · simp [fBody, u, v, payload, noLF]

theorem restricted_iff (w : Chars) :
    (OneLineCode w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) ↔ FenceSlice w := by
  constructor
  · rintro ⟨obs, n, m, k, rfl, hn⟩
    exact ⟨n, m, k, rfl, hn, (sample_iff n m k hn).mp obs⟩
  · rintro ⟨n, m, k, rfl, hn, h⟩
    exact ⟨(sample_iff n m k hn).mpr h, n, m, k, rfl, hn⟩

theorem restricted_type1 (w : Chars) :
    FenceGrammar.grammar.Generates w ↔
      OneLineCode w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n :=
  (FenceGrammar.generates_iff w).trans (restricted_iff w).symm

theorem restricted_not_cnf (g : CNF Char) : ¬ (∀ w, g.Generates w ↔ FenceSlice w) := by
  intro h
  have e : g.Generates = FenceSlice := funext (fun w => propext (h w))
  exact fence_not_pumping (e ▸ g.pumping)

theorem oneLineCode_not_cnf (g : CNF Char) :
    ¬ (∀ w, g.Generates w ↔ OneLineCode w) := by
  intro h
  have e : (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) =
      FenceSlice := by
    funext w
    exact propext (((and_congr_left fun _ => h w)).trans (restricted_iff w))
  exact fence_not_pumping (e ▸ cnf_restrict g)

/-- No restriction on production arity, nullable variables or unit rules. -/
theorem restricted_not_cfg (g : CFG Char) : ¬ (∀ w, g.Generates w ↔ FenceSlice w) := by
  intro h
  have e : g.Generates = FenceSlice := funext (fun w => propext (h w))
  exact fence_not_pumping (e ▸ g.pumping)

/-- The observation is applied to the parse of an arbitrary source document.
The regular restriction has disappeared from the statement. -/
theorem oneLineCode_not_cfg (g : CFG Char) :
    ¬ (∀ w, g.Generates w ↔ OneLineCode w) := by
  intro h
  have e : (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) =
      FenceSlice := by
    funext w
    exact propext ((and_congr_left fun _ => h w).trans (restricted_iff w))
  exact fence_not_pumping (e ▸ cfg_restrict g)

/-- The same separation stated directly on the executable AST. -/
theorem executable_not_cfg (g : CFG Char) :
    ¬ (∀ w, g.Generates w ↔ singleLine (parse (String.mk w))) := by
  simpa [OneLineCode, parses_iff] using oneLineCode_not_cfg g

end CM

namespace CM
/-- The obstruction only needs the fence law on the regular family. This
separates the combinatorial argument from all other implementation choices. -/
theorem fence_observer_lower_bound (P : Chars → Prop)
    (law : ∀ n m k, 3 ≤ n → (P (sample n m k) ↔ m < n ∧ n ≤ k))
    (g : CFG Char) : ¬ (∀ w, g.Generates w ↔ P w) := by
  intro h
  have e : (fun w => g.Generates w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) =
      FenceSlice := by
    funext w
    apply propext
    constructor
    · rintro ⟨der, n, m, k, rfl, hn⟩
      exact ⟨n,m,k,rfl,hn,(law n m k hn).mp ((h _).mp der)⟩
    · rintro ⟨n,m,k,rfl,hn,hmk⟩
      exact ⟨(h _).mpr ((law n m k hn).mpr hmk),n,m,k,rfl,hn⟩
  exact fence_not_pumping (e ▸ cfg_restrict g)

end CM

namespace CM
/-- One separation theorem for exactly the same language, connecting the
strict CSG, the raw-source observation and the unrestricted CFG lower bound. -/
theorem separation :
    (∀ r ∈ Contextual.grammar.rules, Contextual.IsContextual r) ∧
    (∀ w, Contextual.grammar.Generates w ↔
      OneLineCode w ∧ ∃ n m k, w = sample n m k ∧ 3 ≤ n) ∧
    (∀ g : CFG Char, ¬ (∀ w, g.Generates w ↔ Contextual.grammar.Generates w)) := by
  refine ⟨Contextual.strict, fun w =>
    (Contextual.equivalent w).trans (restricted_type1 w), ?_⟩
  intro g h
  exact restricted_not_cfg g (fun w => (h w).trans (Contextual.generates_iff w))
end CM
