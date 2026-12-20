import CM.Sync.Choices.Check
import CM.Sync.Choices.Selection
import CM.Sync.Choices.ForestLower

/-!
# Incorporating exact choices in the three-grammar upper approximation

A regular switch selects the two-line case independently in each factor.
No projection of the intersection is required. For the program domain
we also demand that the first tree edge opens a paragraph. This rejects
the earlier empty-document counterexample. A wrong role can still pass.
-/
namespace CM.Sync.Choices
open IG

private def headPara : Probe Letter Bool :=
  let m : Look.DFA Bool Letter :=
    ⟨[false,true],by intro b; cases b <;> decide,fun a tail =>
      match (Grammar.events a).head? with
      | none => tail
      | some e => decide (e = (true,Surface.Kind.para)),false⟩
  ⟨fun w => decide ((w.flatMap Grammar.events).head? = some (true,Surface.Kind.para)),by
    refine ⟨Bool,m,id,fun w => ?_⟩
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [id_eq] at ih ⊢
      rw [Look.DFA.run_cons,List.flatMap_cons]
      cases h : Grammar.events a with
      | nil => simp [m,h]; exact ih
      | cons e es => simp [m,h]⟩

def programGuard : Probe Letter Bool :=
  (Regular.pull Prod.fst Templates.isProgram).neg.disj (replayFlag.disj headPara)

theorem program_ok {w : Word} (t : treeChoice w) : programGuard.run w = true := by
  change (!Templates.isProgram.run (source w) ||
    (replayFlag.run w || headPara.run w)) = true
  cases e : Templates.isProgram.run (source w) with
  | false => rfl
  | true =>
    rcases (cases_tree w).mp t with ok|h
    · obtain ⟨ops,hs⟩ := (Templates.program_iff _).mp e
      obtain ⟨_,ev⟩ := direct_outline w _ ok
      rw [List.flatMap_map,hs] at ev
      have h := Surface.Machine.blocks_program ops
      rw [Whole.References.blocks_eq,Prod.mk.injEq] at h
      have p : headPara.run w = true := by
        change decide ((w.flatMap (fun a => edges (project a))).head? = some (true,Surface.Kind.para)) = true
        rw [ev]
        simp [Surface.parse,Surface.build,h.1,Surface.tree,Surface.outline,Surface.branch,
          Surface.surround]
      rw [p,Bool.or_true,Bool.or_true]
    · rw [show replayFlag.run w = true from h.2]; rfl

def switch (special general : Lang Letter) (w : Word) : Prop :=
  (twoRuns w ∧ special w) ∨ (¬ twoRuns w ∧ general w)

theorem switch_indexed {A B : Lang Letter} (a : Indexed A) (b : Indexed B) :
    Indexed (switch A B) := by
  let p := Regular.pull (fun a : Letter => a.1) pairTest
  obtain ⟨N,F,g,h⟩ := (a.filter p).union (b.filter p.neg)
  refine ⟨N,F,g,fun w => ?_⟩
  have e : p.run w = true ↔ twoRuns w := pair_iff _
  rw [h,switch,← e]
  change (A w ∧ p.run w = true) ∨ (B w ∧ (!p.run w) = true) ↔ _
  cases p.run w <;> simp

namespace Refined

def structureTest (w : Word) := Grammar.structural w ∧ programGuard.run w = true
def left := switch first (Control.factor Prod.fst fullProbe Paragraph.emphasis)
def right := switch lengthTest (Control.factor Prod.fst fullProbe Paragraph.brackets)
def accepts (w : Word) := structureTest w ∧ left w ∧ right w

theorem three : Indexed structureTest ∧ Indexed left ∧ Indexed right :=
  ⟨Grammar.structural_indexed.filter programGuard,
   switch_indexed first_indexed (Control.factor_indexed alphabet _ _ _),
   switch_indexed length_indexed (Control.factor_indexed alphabet _ _ _)⟩

theorem finiteMeet : FiniteMeet accepts :=
  three.1.finiteMeet.inter (three.2.1.finiteMeet.inter three.2.2.finiteMeet)

theorem necessary {w : Word} (h : language w) : accepts w := by
  obtain ⟨s,l,r⟩ := (Grammar.factors _).mp (Grammar.necessary w h)
  refine ⟨⟨s,program_ok ((decompose w).mp h).2.2⟩,?_⟩
  by_cases d : twoRuns w
  · obtain ⟨a,b⟩ := (two w).mp ⟨d,h⟩
    exact ⟨Or.inl ⟨d,a⟩,Or.inl ⟨d,b⟩⟩
  · exact ⟨Or.inr ⟨d,l⟩,Or.inr ⟨d,r⟩⟩

theorem exact_on_runs {w : Word} (d : twoRuns w) : accepts w ↔ language w := by
  refine ⟨fun h => ?_,necessary⟩
  have a := h.2.1.resolve_right (fun e => e.1 d)
  have b := h.2.2.resolve_right (fun e => e.1 d)
  exact ((two w).mpr ⟨a.2,b.2⟩).2

theorem subset {w : Word} (h : accepts w) : Grammar.accepts w := by
  by_cases d : twoRuns w
  · exact Grammar.necessary _ ((exact_on_runs d).mp h)
  · have a := h.2.1.resolve_left (fun e => d e.1)
    have b := h.2.2.resolve_left (fun e => d e.1)
    exact (Grammar.factors _).mpr ⟨h.1.1,a.2,b.2⟩

theorem improved : Grammar.accepts Grammar.counterexample ∧
    ¬ accepts Grammar.counterexample := by
  refine ⟨Grammar.strict.1,fun h => ?_⟩
  have no : programGuard.run Grammar.counterexample = false := rfl
  exact Bool.false_ne_true (no.symm.trans h.1.2)

theorem strict : ∃ w, accepts w ∧ ¬ language w := by
  obtain ⟨w,s,g,t,bad⟩ := independent.2
  have outside : ¬twoRuns w := by
    rintro ⟨n,m,hn,_,e⟩
    rw [s] at e
    cases n with
    | zero => contradiction
    | succ n =>
      have wrong := congrArg List.head? e
      change some '\\' = some '~' at wrong
      contradiction
  obtain ⟨st,l,r⟩ := (Grammar.factors _).mp g
  exact ⟨w,⟨⟨st,program_ok t⟩,.inr ⟨outside,l⟩,.inr ⟨outside,r⟩⟩,
    fun h => bad ((decompose w).mp h).2.1⟩

theorem separation : FiniteMeet accepts ∧ ¬ Indexed accepts ∧ ¬ Whole.Lower.MCFL accepts :=
  ⟨finiteMeet,lower Prod.fst fullProbe (fun _ h => (subset h).2)
    (fun xs _ => ⟨_,necessary ⟨xs,rfl⟩,source_eq xs⟩)⟩

theorem exact_iff (w : Word) : language w ↔
    accepts w ∧ (¬twoRuns w → ownership w ∧ treeChoice w) := by
  constructor
  · intro h
    exact ⟨necessary h,fun _ => ((decompose _).mp h).2⟩
  · rintro ⟨h,other⟩
    by_cases d : twoRuns w
    · exact (exact_on_runs d).mp h
    · exact (Grammar.exact_iff w).mpr ⟨subset h,other d⟩

end Refined
end CM.Sync.Choices
