import CM.Transducer.Trace

namespace CM.Transducer
open Sync.TreeCodec Whole.Lower

/-- No coupling between source length and code length. -/
def Output (xs : Chars) (ys : Tape) :=
  ∃ d, Translate xs d ∧ encode d = ys

theorem output_iff (xs : Chars) (ys : Tape) :
    Output xs ys ↔ encode (Surface.parse (String.mk xs)) = ys := by
  simp [Output,translate_iff]

variable {A : Type}

def forget (p : Ports A Symbol) : Ports A Surface.Edge :=
  ⟨p.input,fun a => (p.output a).filterMap event⟩

theorem forget_exact (p : Ports A Symbol) (L : IG.Lang A) (e : Runs p L = Output) :
    Runs (forget p) L = StructureOut := by
  funext xs es
  apply propext
  constructor
  · rintro ⟨z,h,src,rfl⟩
    have out : Runs p L xs (z.flatMap p.output) := ⟨z,h,src,rfl⟩
    rw [e,output_iff] at out
    rw [structure_iff,← events_encode,out,List.filterMap_flatMap]
    rfl
  · intro h
    have out : Runs p L xs (encode (Surface.parse (String.mk xs))) := by
      rw [e,output_iff]
    obtain ⟨z,hz,src,eq⟩ := out
    refine ⟨z,hz,src,?_⟩
    rw [← (structure_iff _ _).mp h,← events_encode,← eq,List.filterMap_flatMap]
    rfl

theorem output_separation (p : Ports A Symbol) (L : IG.Lang A)
    (e : Runs p L = Output) : ¬ IG.Indexed L ∧ ¬ MCFL L :=
  separation _ _ (forget_exact p L e)

theorem no_output_machine {N F : Type} (g : IndexedMachine N F A Symbol) :
    g.Translates ≠ Output :=
  fun eq => (output_separation g.ports g.rules.Generates eq).1 (IG.Indexed.base _)

end CM.Transducer
