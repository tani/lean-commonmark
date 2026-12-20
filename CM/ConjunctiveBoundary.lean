import CM.ConjunctiveMarkdown
import CM.ConjunctiveIG

namespace CM.CIG
open Surface

theorem strict_extension :
    (∀ {L : IG.Lang Char}, IG.Indexed L → Conjunctive L) ∧
    ∃ L : IG.Lang Char, Conjunctive L ∧ ¬ IG.Indexed L :=
  ⟨fun h => of_indexed h, _,Paragraph.source_separation⟩

/-- A grammar inspecting separate projections alone cannot recover even
the relative order of tags and source. This does not rule out conjunctions
that inspect the interleaving. -/
theorem no_separate_tracks :
    ¬ ∃ P : Chars → List Edge → List Bool → Prop,
      ∀ w, language w ↔ P (source w) (events w) (bindings w) := by
  rintro ⟨P,h⟩
  let xs := Machine.program []
  let d := Surface.parse (String.mk xs)
  have trees : d.trees ≠ [] := by
    intro e
    have k : interpret d = [.para (CM.inlines {} (String.mk xs))] :=
      (interpret_parse _).trans (Machine.parse_program [])
    rw [interpret,e] at k
    contradiction
  let ts : Word := (outline d.trees).map (fun e => .inr (.inr e)) ++
    (defTrack d).map (fun b => .inr (.inl b))
  have a : source ts = [] ∧ events ts = outline d.trees ∧ bindings ts = defTrack d := by
    simp [ts,source,events,bindings,List.filterMap_append,List.filterMap_map,
      Function.comp_def,event,binding]
  have good := (h _).mp (show language (annotate xs) from ⟨_,rfl⟩)
  rw [source_annotate,events_annotate,bindings_annotate] at good
  change P xs (outline d.trees) (defTrack d) at good
  let raw : Word := xs.map Sum.inl
  have left : language (raw ++ ts) := by
    apply (h _).mpr
    rw [show source (raw ++ ts) = source raw ++ source ts from List.filterMap_append,
        show events (raw ++ ts) = events raw ++ events ts from List.filterMap_append,
        show bindings (raw ++ ts) = bindings raw ++ bindings ts from List.filterMap_append,
        a.1,a.2.1,a.2.2,List.append_nil,show events raw = [] from rfl,
        show bindings raw = [] from rfl,List.nil_append,List.nil_append,show source raw = xs from rfl]
    exact good
  have right : language (ts ++ raw) := by
    apply (h _).mpr
    rw [show source (ts ++ raw) = source ts ++ source raw from List.filterMap_append,
        show events (ts ++ raw) = events ts ++ events raw from List.filterMap_append,
        show bindings (ts ++ raw) = bindings ts ++ bindings raw from List.filterMap_append,
        a.1,a.2.1,a.2.2,List.nil_append,show events raw = [] from rfl,
        show bindings raw = [] from rfl,List.append_nil,List.append_nil,show source raw = xs from rfl]
    exact good
  have l : source (raw ++ ts) = xs := by
    rw [show source (raw ++ ts) = source raw ++ source ts from List.filterMap_append,a.1,
        List.append_nil]; rfl
  have r : source (ts ++ raw) = xs := by
    rw [show source (ts ++ raw) = source ts ++ source raw from List.filterMap_append,a.1,
        List.nil_append]; rfl
  obtain ⟨w,_,_,u⟩ := unique xs
  have eq := (u _ left l).trans (u _ right r).symm
  have ne : outline d.trees ≠ [] := by
    cases e : d.trees with
    | nil => exact False.elim (trees e)
    | cons t rest => cases t <;> simp [outline,branch,surround]
  unfold ts at eq
  cases e : outline d.trees with
  | nil => exact ne e
  | cons x more =>
    rw [e,List.map_cons,List.cons_append,List.cons_append] at eq
    have con := congrArg List.head? eq
    simp [raw,xs,Machine.program] at con

end CM.CIG
