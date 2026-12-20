import CM.Whole.Analysis
import CM.Whole.Deferred
import CM.Whole.DirectProof
import CM.Whole.DyckMCFL
import CM.Whole.Opening
import CM.Whole.Sharing
import CM.Whole.Slice

/-!
# Two encodings of the entire CommonMark interpretation

For the same source and AST, the expanded tape repeats each resolved
target, and the shared tape can recover a target through the source
definition table. Both admit a regular observation with a non-MCFL
inverse image. On a different, three-link slice, they behave differently.
Two direct links expose a separate obstruction to value-based sharing.

See `results` for unconditional theorems, and `separation_of_triple`
for the consequence of the published non-IL theorem. That theorem is
a named premise, not a project axiom.
-/
namespace CM.Whole

/-- The very same document is checked by the inline control traces and
the deferred reference pass. No outputs are silently thrown away. -/
theorem analysis_iff (s : String) (d : Document) :
    Analysis.Derives s d ↔ ∃ m ∈ ExtRefs.stores [()],
      Deferred.grammar.Generates (Deferred.events m s) ∧ Deferred.finish m s = d :=
  (Analysis.derives_iff s d).trans (Deferred.parses_iff s d)

theorem same_analysis (xs : Chars) (d : Document) :
    language (encode xs d) ↔ Sharing.language (Sharing.write xs d) :=
  (encoded_iff xs d).trans (Sharing.encoded_iff xs d).symm

/-- All clauses checked in Lean without an assumption on the Dyck copy
language. In particular its positive three-component MCFG is explicit. -/
theorem results :
    ¬ Lower.MCFL language ∧
    ¬ Lower.MCFL Sharing.language ∧
    projection language = copies ∧
    Lower.Conventional copies ∧
    (IG.Indexed language → IG.Indexed copies) ∧
    (IG.Indexed Sharing.language → IG.Indexed copies) ∧
    (∀ t, Sharing.language t ∧ gate.run t = true ↔ SharedSlice.grammar.Generates t) :=
  ⟨not_mcfl, Sharing.not_mcfl, projection_eq, TripleGrammar.conventional,
   indexed_implies_triple, Direct.indexed_implies_triple, Sharing.slice_iff⟩

/-- The single external premise is sufficient for *both* non-IL conclusions. -/
theorem both_not_indexed_of_triple (external : ¬ IG.Indexed copies) :
    ¬ IG.Indexed language ∧ ¬ IG.Indexed Sharing.language :=
  ⟨not_indexed_of_triple external, Direct.not_indexed_of_triple external⟩

/-- The three-link restriction alone already forces the obstruction. -/
theorem restricted_implies_triple
    (h : IG.Indexed (fun t => language t ∧ gate.run t = true)) : IG.Indexed copies := by
  rw [← projection_eq]
  exact h.emit output

end CM.Whole
