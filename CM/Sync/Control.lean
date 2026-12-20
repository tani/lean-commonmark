import CM.Sync.Stage

/-!
# Reading the coarse observation from an existing alphabet

A regular observer can supply the single Boolean used in both stage
grammars. Each factor takes the union of its two fixed-letter preimages,
guarded by complementary regular tests on the original word.
-/
namespace CM.Sync.Control
open IG

variable {A : Type}

def agrees (raw : A → Char) (obs : Probe A Bool) (w : List A) : Prop :=
  obs.run w = Stage.status (w.map raw)

def factor (raw : A → Char) (obs : Probe A Bool) (g : Paragraph.G) (w : List A) : Prop :=
  Stage.factor g (w.map (fun a => (raw a,obs.run w)))

theorem factor_indexed (d : PEG.Finite.Domain A) (raw : A → Char) (obs : Probe A Bool)
    (g : Paragraph.G) : Indexed (factor raw obs g) := by
  have fixed (b : Bool) := (Stage.factor_indexed g).preimage d (fun a => (raw a,b))
  obtain ⟨N,F,grammar,hg⟩ :=
    ((fixed true).filter obs).union ((fixed false).filter obs.neg)
  refine ⟨N,F,grammar,fun w => ?_⟩
  rw [hg]
  cases h : obs.run w <;> simp [factor,Probe.neg,Probe.map,h]

/-- On the empty source no letter carries a flag. The initial observation
must therefore already agree with the negative status of that source. -/
theorem two (raw : A → Char) (obs : Probe A Bool) (h0 : obs.run [] = false) (w : List A) :
    agrees raw obs w ↔ factor raw obs Paragraph.emphasis w ∧
      factor raw obs Paragraph.brackets w := by
  rw [factor,factor,← Stage.two,Stage.canonical]
  have project : (w.map (fun a => (raw a,obs.run w))).map Prod.fst = w.map raw := by
    rw [List.map_map]; rfl
  rw [project]
  unfold agrees Stage.mark
  simp only [List.map_map,Function.comp_def]
  constructor
  · intro h; rw [h]
  · intro h
    cases w with
    | nil => exact h0
    | cons x xs => exact congrArg Prod.snd (List.cons.inj h).1

theorem finiteMeet (d : PEG.Finite.Domain A) (raw : A → Char) (obs : Probe A Bool)
    (h0 : obs.run [] = false) : FiniteMeet (agrees raw obs) :=
  FiniteMeet.two (factor_indexed d raw obs _) (factor_indexed d raw obs _)
    (two raw obs h0)

end CM.Sync.Control
