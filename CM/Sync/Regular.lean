import CM.Surface
import CM.Ext.Probe

/-! Regular constraints in either scan direction. The conversion is a proof
construction. The executable test of a pullback only maps the input. -/
namespace CM.Sync.Regular

variable {A B : Type}

theorem observer (p : IG.Probe A Bool) :
    ∃ (Q : Type) (o : Whole.Lower.Observer A Q),
      ∀ w, o.accept (o.run w) ↔ p.run w = true := by
  classical
  obtain ⟨Q,m,out,h⟩ := p.finite
  let o : Whole.Lower.Observer A (Q → Bool) :=
    { states := ExtRefs.functions [false,true] false m.states
      all := ExtRefs.functions_all [false,true] (by intro b; cases b <;> simp)
        false m.states m.all
      start := out
      step := fun f a q => f (m.step a q)
      accept := fun f => f m.eof = true }
  have aux (w : List A) (f : Q → Bool) :
      w.foldl o.step f m.eof = f (m.run w) := by
    induction w generalizing f with
    | nil => rfl
    | cons a w ih => exact ih (o.step f a)
  refine ⟨_,o,fun w => ?_⟩
  change w.foldl o.step out m.eof = true ↔ _
  rw [aux,h]

theorem test {Q : Type} (o : Whole.Lower.Observer A Q) :
    ∃ p : IG.Probe A Bool, ∀ w, p.run w = true ↔ o.accept (o.run w) :=
  ⟨o.guard,o.guard_iff⟩

def pull (raw : A → B) (p : IG.Probe B Bool) : IG.Probe A Bool :=
  ⟨fun w => p.run (w.map raw),by
    obtain ⟨Q,m,out,h⟩ := p.finite
    let d : IG.Look.DFA Q A := ⟨m.states,m.all,fun a => m.step (raw a),m.eof⟩
    refine ⟨Q,d,out,fun w => ?_⟩
    have e : d.run w = m.run (w.map raw) := by
      induction w with
      | nil => rfl
      | cons a w ih => rw [IG.Look.DFA.run_cons,ih]; rfl
    rw [e,h]⟩

@[simp] theorem pull_run (raw : A → B) (p : IG.Probe B Bool) (w : List A) :
    (pull raw p).run w = p.run (w.map raw) := rfl

end CM.Sync.Regular
