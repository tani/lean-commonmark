import CM.Sync.Choices.Factor

/-!
# Lower bounds with the reference environment fixed to empty

On a program there are no reference definitions. On a fence template
the observation only asks whether the block pass emitted a single code
block, which is independent of all inline choices. Thus comparing just
the forest still suffices for both separations, without checking either
the definition tape or the ownership track.
-/
namespace CM.Sync.Choices
open Surface.Machine Whole.References

private def forest (xs : Chars) : List Surface.Tree :=
  (extract (normalize (String.mk xs))).1.map (Surface.tree (Surface.presence []))

private theorem program_same (ops : List Op) :
    forest (program ops) = (Surface.parse (String.mk (program ops))).trees := by
  have h := blocks_program ops
  rw [blocks_eq,Prod.mk.injEq] at h
  simp only [forest,Surface.parse,Surface.build,Surface.presence_eq,h.2]
  rfl

/-- A singleton code block keeps both its strings regardless of the
presence table supplied to the inline grammar. -/
private theorem code_same (xs : Chars) (i s : String) :
    forest xs = [.code i s] ↔ (Surface.parse (String.mk xs)).trees = [.code i s] := by
  unfold forest Surface.parse
  generalize extract (normalize (String.mk xs)) = p
  obtain ⟨bs,ds⟩ := p
  have same (m : Whole.Deferred.Presence) (u : List Block) :
      u.map (Surface.tree m) = [.code i s] ↔ u = [.code i s] := by
    cases u with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff]
      cases b <;> rw [Surface.tree] <;> simp
  simp only [Surface.build,same]

private theorem positive_same (xs : Chars) (yes : Stage.status xs = true) :
    forest xs = (Surface.parse (String.mk xs)).trees := by
  cases hp : Templates.isProgram.run xs with
  | true =>
    obtain ⟨ops,rfl⟩ := (Templates.program_iff _).mp hp
    exact program_same ops
  | false =>
    cases hf : Templates.isFence.run xs with
    | true =>
      obtain ⟨i,s,eq⟩ := (Stage.status_code ((Templates.fence_iff _).mp hf)).mp yes
      exact ((code_same _ _ _).mpr eq).trans eq.symm
    | false => simp [Stage.status_outside hp hf] at yes

private theorem observation (xs : Chars) :
    ((Templates.isProgram.run xs && (Surface.outline (forest xs)).all Surface.permitted) ||
      (Templates.isFence.run xs &&
        decide (Surface.outline (forest xs) = Surface.surround .codeBlock))) =
      Stage.status xs := by
  apply Bool.eq_iff_iff.mpr
  cases hp : Templates.isProgram.run xs with
  | true =>
    obtain ⟨ops,rfl⟩ := (Templates.program_iff _).mp hp
    have no : Templates.isFence.run (program ops) ≠ true := by
      intro hf
      have e := Fence.template_first ((Templates.fence_iff _).mp hf)
      change some '\\' = some '~' at e
      contradiction
    rw [Bool.eq_false_iff.mpr no,Bool.false_and,Bool.or_false,Bool.true_and,
      program_same,inspect_program,Stage.status_program]
  | false =>
    cases hf : Templates.isFence.run xs with
    | true =>
      rw [Bool.false_and,Bool.false_or,Bool.true_and,decide_eq_true_eq,
        Surface.OnlyCode.outline_iff,Stage.status_code ((Templates.fence_iff _).mp hf)]
      simp only [code_same,Fence.OnlyCode]
    | false => simp [Stage.status_outside hp hf]

theorem forest_sound (w : Word) (h : forestChoice (Surface.presence []) w) :
    Control.agrees Prod.fst fullProbe w := by
  change (direct w).map Surface.Document.trees = some (forest (source w)) at h
  cases hd : direct w with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h
    have ht : d.trees = forest (source w) := Option.some.inj h
    obtain ⟨on,es⟩ := direct_outline w d hd
    have src : (w.map project).map Prod.fst = source w := by rw [List.map_map]; rfl
    change query (w.map project) = Stage.status (source w)
    simp only [query,on,Bool.true_and,es,ht,src]
    exact observation _

theorem forest_separation :
    ¬ IG.Indexed (forestChoice (Surface.presence [])) ∧
    ¬ Whole.Lower.MCFL (forestChoice (Surface.presence [])) := by
  apply lower Prod.fst fullProbe forest_sound
  intro xs yes
  refine ⟨annotate xs,?_,source_eq xs⟩
  change (direct (annotate xs)).map Surface.Document.trees = some (forest (source (annotate xs)))
  rw [source_eq,(direct_iff xs).mpr (status_packed xs yes),positive_same xs yes]
  rfl

end CM.Sync.Choices
