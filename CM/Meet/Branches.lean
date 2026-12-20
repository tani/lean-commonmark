import CM.Meet.Binary

/-!
# Guarding binary literal checks by a fixed pattern

Each branch checks the full synchronized graph on its own regular domain.
It accepts every word outside that domain.
-/
namespace CM.Meet
open IG Sync

namespace Runs

def probe : Chars → Probe Char Bool
  | [] => Probe.done
  | c :: cs => Probe.skipping (· == c) (probe cs)

theorem probe_iff (pattern xs : Chars) :
    (probe pattern).run xs = true ↔ bounded pattern xs := by
  induction pattern generalizing xs with
  | nil => exact List.isEmpty_iff
  | cons c cs ih => exact ih (xs.dropWhile (· == c))

/-- Each input letter advances the certified automaton through its
whole image, including the empty image. -/
def onImage {A : Type} (f : A → Chars) (pattern : Chars) : Probe A Bool :=
  ⟨fun w => (probe pattern).run (w.flatMap f),by
    obtain ⟨Q,m,out,eq⟩ := (probe pattern).finite
    let a : Look.DFA Q A := ⟨m.states,m.all,fun x q => (f x).foldr m.step q,m.eof⟩
    have aux (w : List A) : a.run w = m.run (w.flatMap f) := by
      induction w with
      | nil => rfl
      | cons x xs ih =>
        rw [Look.DFA.run_cons,ih]
        simp only [a,List.flatMap_cons,Look.DFA.run,List.foldr_append]
    exact ⟨_,a,out,fun w => by rw [aux,eq]⟩⟩

theorem image_iff {A : Type} (f : A → Chars) (pattern : Chars) (w : List A) :
    (onImage f pattern).run w = true ↔ bounded pattern (w.flatMap f) :=
  probe_iff _ _

end Runs

namespace Binary

def guard (pattern : Chars) : Probe Letter Bool :=
  (Sync.Regular.pull Prod.fst rawTest).conj (Runs.onImage inputBits pattern)

theorem guard_iff (pattern : Chars) (w : Word) :
    (guard pattern).run w = true ↔ domain w ∧ Runs.bounded pattern (w.flatMap inputBits) := by
  change (rawTest.run (source w) && (Runs.onImage inputBits pattern).run w) = true ↔ _
  rw [Bool.and_eq_true,raw_iff,Runs.image_iff]

theorem branch (pattern : Chars) :
    FiniteMeet (fun w => domain w → Runs.bounded pattern (w.flatMap inputBits) → language w) := by
  have outside := Indexed.regularTest Sync.alphabet (guard pattern).neg
  obtain ⟨ls,h,e⟩ := outside.finiteMeet.union (bounded_meet pattern)
  refine ⟨ls,h,fun w => ?_⟩
  rw [← e]
  have reject : (guard pattern).neg.run w = true ↔
      ¬(domain w ∧ Runs.bounded pattern (w.flatMap inputBits)) := by
    rw [← guard_iff]
    change (!(guard pattern).run w) = true ↔ _
    cases (guard pattern).run w <;> decide
  simp only [reject]
  constructor
  · intro ok
    by_cases m : domain w ∧ Runs.bounded pattern (w.flatMap inputBits)
    · exact .inr ⟨m.1,m.2,ok m.1 m.2⟩
    · exact .inl m
  · rintro (no|⟨_,_,yes⟩) d b
    · exact False.elim (no ⟨d,b⟩)
    · exact yes

end Binary
end CM.Meet
