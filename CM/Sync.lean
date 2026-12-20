import CM.Sync.Boundary
import CM.Sync.Outline

/-!
# Synchronous CommonMark

`language` is the graph of the existing parser with one letter per
Unicode scalar. `Grammar.accepts` is a necessary condition on the very same
alphabet with three ordinary indexed factors. The two languages are
provably different. `Grammar.exact_iff` isolates the two remaining obligations.
-/
namespace CM.Sync
open IG Whole.Lower

theorem classification : ¬ Indexed language ∧ ¬ MCFL language :=
  ⟨not_indexed,not_mcfl⟩

theorem unique (xs : Chars) :
    ∃ w, language w ∧ source w = xs ∧ ∀ v, language v → source v = xs → v = w := by
  refine ⟨_,⟨xs,rfl⟩,source_eq xs,fun v hv e => ?_⟩
  exact ((canonical _).mp hv).trans (congrArg annotate e)

/-- Observable stage obtained entirely from the structural projection. -/
def observe (w : Shape) : List (Char × Bool) :=
  let b := query w
  w.map fun a => (a.1,b)

theorem observe_shape (xs : Chars) : observe (shape xs) = Stage.mark xs := by
  rw [observe,query_shape]
  unfold Stage.mark
  exact List.map_map.symm.trans (congrArg (List.map (fun c => (c,Stage.status xs))) (shape_source xs))

namespace Grammar

def events (a : Letter) : List Surface.Edge := edges (project a)

def structural (w : Word) : Prop :=
  (Outline.valid (w.flatMap events) ∧ Layout.probe.run w = true) ∧ roleTest.run w = true

theorem structural_indexed : Indexed structural :=
  ((Outline.indexed alphabet events).filter Layout.probe).filter roleTest

def accepts (w : Word) := structural w ∧ Control.agrees Prod.fst fullProbe w

theorem factors (w : Word) :
    accepts w ↔ structural w ∧ Control.factor Prod.fst fullProbe Paragraph.emphasis w ∧
      Control.factor Prod.fst fullProbe Paragraph.brackets w :=
  and_congr_right fun _ => Control.two _ _ rfl w

theorem finiteMeet : FiniteMeet accepts :=
  structural_indexed.finiteMeet.inter (Control.finiteMeet alphabet _ _ rfl)

theorem necessary (w : Word) (hw : language w) : accepts w := by
  refine ⟨?_,sound w hw⟩
  obtain ⟨xs,rfl⟩ := hw
  refine ⟨⟨?_,Layout.accepts xs⟩,roleTest_ok xs⟩
  have eq : (annotate xs).flatMap events = (shape xs).flatMap edges := by
    rw [shape,List.flatMap_map]; rfl
  rw [eq,shape_edges]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨[],rfl⟩

theorem separation : FiniteMeet accepts ∧ ¬ Indexed accepts ∧ ¬ MCFL accepts :=
  ⟨finiteMeet,lower Prod.fst fullProbe (fun _ h => h.2)
    (fun xs _ => ⟨_,necessary _ ⟨xs,rfl⟩,source_eq xs⟩)⟩

/-- A nonempty one-paragraph source, paired with the empty syntax tree.
The grammar passes it. The canonical decoder rejects it. -/
def counterexample : Word :=
  (Surface.Machine.program []).map fun c => (c,.text,false,default)

theorem strict : accepts counterexample ∧ ¬ language counterexample := by
  constructor
  · refine ⟨⟨⟨⟨[],rfl⟩,rfl⟩,rfl⟩,?_⟩
    change true = Stage.status (Surface.Machine.program [])
    exact ((Stage.status_program []).mpr ⟨rfl,rfl⟩).symm
  · intro h
    have eq : counterexample = annotate (Surface.Machine.program []) :=
      (canonical _).mp h
    have decoded : reconstruct counterexample = some [] := rfl
    have e := reconstruct_eq (String.mk (Surface.Machine.program []))
    rw [Surface.Machine.parse_program] at e
    rw [eq] at decoded
    exact absurd (decoded.symm.trans e) (by simp)

theorem exact_iff (w : Word) :
    language w ↔ accepts w ∧ ownership w ∧ treeChoice w := by
  constructor
  · intro h
    exact ⟨necessary _ h,((decompose _).mp h).2⟩
  · rintro ⟨g,roles,tree⟩
    exact (decompose _).mpr ⟨g.1.1.2,roles,tree⟩

/-- Sufficient, not assumed. This theorem is not an unconditional upper
bound on the graph. -/
theorem of_choices (r : FiniteMeet ownership) (t : FiniteMeet treeChoice) :
    FiniteMeet language := by
  rw [show language = _ from funext (fun w => propext (exact_iff w))]
  exact finiteMeet.inter (r.inter t)

end Grammar
end CM.Sync
