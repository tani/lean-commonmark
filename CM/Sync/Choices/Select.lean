import CM.Sync.Union
import CM.Sync.Trace

/-!
# Regular selection among finite intersections of indexed languages

For each observer state, the corresponding grammar constraints are guarded
by the regular alternative that the final state is different. Conjoining
all guarded constraints needs only the sum of the branch sizes.
-/
namespace CM.IG

theorem Indexed.regularTest {A : Type} (d : PEG.Finite.Domain A) (p : Probe A Bool) :
    Indexed (fun w => p.run w = true) := by
  have all : Indexed (fun _ : List A => True) := by
    have e (w : List A) : w.flatMap (fun _ => ([] : List Surface.Edge)) = [] := by
      induction w <;> simp_all
    simpa [e,CIG.Tracks.matchTree] using Sync.Trace.tree_indexed d (fun _ => [])
  simpa using all.filter p

/-- The type of observations need not be finite. The observer already
certifies that all outputs come from a fixed finite state set. -/
theorem FiniteMeet.select {A X : Type} (d : PEG.Finite.Domain A) (p : Probe A X)
    (L : X → Lang A) (h : ∀ x, FiniteMeet (L x)) :
    FiniteMeet (fun w => L (p.run w) w) := by
  classical
  obtain ⟨Q,m,out,eq⟩ := p.finite
  have guarded (q : Q) : FiniteMeet (fun w => m.run w ≠ q ∨ L (out q) w) := by
    have test := Indexed.regularTest d (Probe.dfa m fun r => decide (r ≠ q))
    simpa only [Probe.dfa,decide_eq_true_eq] using test.finiteMeet.union (h (out q))
  have checks (qs : List Q) :
      FiniteMeet (fun w => ∀ q ∈ qs, m.run w ≠ q ∨ L (out q) w) := by
    induction qs with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons q qs ih => simpa only [List.forall_mem_cons] using (guarded q).inter ih
  obtain ⟨fs,indexed,accept⟩ := checks m.states
  refine ⟨fs,indexed,fun w => ?_⟩
  simp only [← accept,← eq]
  constructor
  · intro hw q _
    by_cases e : m.run w = q
    · exact .inr (e ▸ hw)
    · exact .inl e
  · intro hw
    exact (hw (m.run w) (m.all _)).resolve_left (fun ne => ne rfl)

end CM.IG
