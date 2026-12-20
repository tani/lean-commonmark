import CM.Sync.Choices.RoleLower
import CM.Sync.Choices.Fence
import CM.Sync.Choices.FenceRole
import CM.Sync.Choices.Select
import CM.Sync

/-!
# Both obligations on the same, unbounded family

The input contains n tildes, LF and m tildes, with n ≥ 3 and m > 0.
The factors below constrain the original alphabet with all roles, flags,
glyphs and tree fields. None calls the Markdown parser. In the proof the
parser is used only on the specification side of the equivalence.
-/
namespace CM.Sync.Choices
open IG

theorem owner_iff (w : Word) (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m)
    (e : source w = ticks n ++ ['\n'] ++ ticks m) :
    ownership w ↔ (roleTest (if n ≤ m then Role.fenceClose else Role.codeBlock)).run w = true := by
  rw [role_iff _ _ _ _ e]
  simp only [ownership,e]
  by_cases le : n ≤ m
  · rw [if_pos le,fence_roles n m hn le]
  · rw [if_neg le,fence_roles_short n m hn hm (by omega)]

theorem ownership_not_regular :
    ¬ ∃ p : IG.Probe Letter Bool, ∀ w, pair (source w) →
      (p.run w = true ↔ ownership w) :=
  ownership_not_regular_of owner_iff

def owners (w : Word) : Prop :=
  (closeRun w ∧ (roleTest .fenceClose).run w = true) ∨
  (shortRun w ∧ (roleTest .codeBlock).run w = true)

theorem owners_iff (w : Word) : twoRuns w ∧ ownership w ↔ owners w := by
  rw [case_iff,or_and_right]
  apply or_congr
  · apply and_congr_right
    rintro ⟨n,m,hn,le,e⟩
    simpa only [if_pos le] using owner_iff w n m hn (by omega) e
  · apply and_congr_right
    rintro ⟨n,m,hn,hm,lt,e⟩
    simpa only [if_neg (Nat.not_le.mpr lt)] using owner_iff w n m hn hm e

theorem ownership_indexed : Indexed (fun w => twoRuns w ∧ ownership w) := by
  rw [show (fun w => twoRuns w ∧ ownership w) = owners from funext fun w =>
    propext (owners_iff w)]
  exact (close_indexed.filter (roleTest .fenceClose)).union
    (short_indexed.filter (roleTest .codeBlock))

/-- Merge role and field checks into the same width-comparison grammar.
The placement rule is checked here, so no further factor is needed. -/
def first (w : Word) : Prop :=
  (((closeRun w ∧ (roleTest .fenceClose).run w = true) ∧ emptyTest.run w = true) ∨
   ((shortRun w ∧ (roleTest .codeBlock).run w = true) ∧ bodyTest.run w = true)) ∧
  Layout.probe.run w = true

theorem first_indexed : Indexed first :=
  (((close_indexed.filter (roleTest .fenceClose)).filter emptyTest).union
   ((short_indexed.filter (roleTest .codeBlock)).filter bodyTest)).filter Layout.probe

private theorem merge (w : Word) :
    owners w ∧ format w ∧ Layout.probe.run w = true ↔ first w := by
  by_cases c : closeRun w
  · have n : ¬shortRun w := disjoint c
    simp [first,owners,format,c,n,and_assoc]
  · by_cases s : shortRun w <;> simp [first,owners,format,c,s,and_assoc]

theorem two (w : Word) :
    twoRuns w ∧ language w ↔ first w ∧ lengthTest w := by
  rw [← merge,← owners_iff,decompose]
  have eq := tree_iff w
  constructor
  · rintro ⟨d,l,r,t⟩
    have fg := eq.mp ⟨d,t⟩
    exact ⟨⟨⟨d,r⟩,fg.1,l⟩,fg.2⟩
  · rintro ⟨⟨⟨d,r⟩,f,l⟩,g⟩
    exact ⟨d,l,r,(eq.mpr ⟨f,g⟩).2⟩

theorem language_meet : FiniteMeet (fun w => twoRuns w ∧ language w) :=
  FiniteMeet.two first_indexed length_indexed two

theorem no_replay (w : Word) (input : twoRuns w) (good : language w) :
    direct w = some (Surface.parse (String.mk (source w))) :=
  (choice_direct (pair_packed input)).mp ((decompose _).mp good).2.2

/-- Given an exact result on the two-run domain, only the complement is left.
The complement is applied to the regular template, never to an IG. -/
theorem outside_indexed : Indexed (fun w => ¬twoRuns w) := by
  let check := (Regular.pull (fun a : Letter => a.1) pairTest).neg
  have h : (fun w => ¬twoRuns w) = fun w => check.run w = true := by
    funext w
    change (¬pair (source w)) = ((!pairTest.run (source w)) = true)
    rw [← pair_iff]
    simp
  rw [h]
  exact Indexed.regularTest alphabet check

theorem remaining {L : Lang Letter} (inside : FiniteMeet (fun w => twoRuns w ∧ L w)) :
    FiniteMeet L ↔ FiniteMeet (fun w => ¬twoRuns w ∧ L w) := by
  refine ⟨outside_indexed.finiteMeet.inter,fun rest => ?_⟩
  have e : (fun w => (twoRuns w ∧ L w) ∨ (¬twoRuns w ∧ L w)) = L := by
    funext w
    by_cases h : twoRuns w <;> simp [h]
  exact e ▸ inside.union rest

theorem remainder :
    (FiniteMeet ownership ↔ FiniteMeet (fun w => ¬twoRuns w ∧ ownership w)) ∧
    (FiniteMeet treeChoice ↔ FiniteMeet (fun w => ¬twoRuns w ∧ treeChoice w)) ∧
    (FiniteMeet language ↔ FiniteMeet (fun w => ¬twoRuns w ∧ language w)) :=
  ⟨remaining ownership_indexed.finiteMeet,remaining tree_meet,remaining language_meet⟩

end CM.Sync.Choices
