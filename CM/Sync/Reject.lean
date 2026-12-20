import CM.Sync.Stack

/-!
# Two explicit negative grammars

We never assume indexed languages closed under complement. Mismatched
emphasis markers and failed zero tests both witness an irreversible error.
The trash state consumes the remainder. An unterminated emphasis stack
is detected separately by a pop at the end of the word.
-/
namespace CM.Sync.Paragraph.Reject
open IG Surface.Machine

def rest : List R := [
  .copy .trash [],
  .copy .trash (next (.push false) .trash),
  .copy .trash (next (.push true) .trash),
  .copy .trash (next (.pop false) .trash),
  .copy .trash (next (.pop true) .trash),
  .copy .trash (next .inc .trash),
  .copy .trash (next .dec .trash),
  .copy .trash (next .zero .trash) ]

def emRules : List R := [
  .push .init .scan none,
  .push .scan (.emit false) (some false),
  .push .scan (.emit true) (some true),
  .copy (.emit false) (next (.push false)),
  .copy (.emit true) (next (.push true)),
  .pop .scan (some false) (next (.pop false)),
  .pop .scan (some true) (next (.pop true)),
  .copy .scan (next .inc),
  .copy .scan (next .dec),
  .copy .scan (next .zero),
  .pop .scan (some false) [],
  .pop .scan (some true) [],
  .pop .scan (some false) (next (.pop true) .trash),
  .pop .scan (some true) (next (.pop false) .trash),
  .pop .scan none (next (.pop false) .trash),
  .pop .scan none (next (.pop true) .trash) ]

def brRules : List R := [
  .push .init .scan none,
  .push .scan (.emit true) (some true),
  .copy (.emit true) (next .inc),
  .pop .scan (some true) (next .dec),
  .pop .scan none (next .dec .init),
  .pop .scan none (next .zero .init),
  .copy .scan (next (.push false)),
  .copy .scan (next (.push true)),
  .copy .scan (next (.pop false)),
  .copy .scan (next (.pop true)),
  .pop .scan (some true) (next .zero .trash) ]

def em : G := ⟨.init,emRules ++ rest⟩
def br : G := ⟨.init,brRules ++ rest⟩

private theorem trash {g : G} (m : ∀ r ∈ rest, r ∈ g.rules)
    (s : List Flag) (w : List Op) : g.Derives .trash s w := by
  induction w with
  | nil => exact .copy (m _ (by simp [rest])) .nil
  | cons a w ih =>
    have mem : IG.Rule.copy .trash (next a .trash) ∈ rest := by
      cases a <;> try (rename_i b; cases b)
      all_goals simp [rest]
    exact .copy (m _ mem) ((letter ..).mpr ⟨_,rfl,ih⟩)

private theorem em_trash (s w) : em.Derives .trash s w :=
  trash (fun _ h => List.mem_append_right emRules h) s w
private theorem br_trash (s w) : br.Derives .trash s w :=
  trash (fun _ h => List.mem_append_right brRules h) s w

private theorem not_rest {x} (h : x ≠ State.trash) (g : G) (s w) :
    ¬ ∃ r ∈ rest, head r = x ∧ step g s w r := by
  simp [rest,head,Ne.symm h]

private theorem em_via (x : State) (s w) (h : x ≠ .trash) :
    em.Derives x s w ↔ ∃ r ∈ emRules, head r = x ∧ step em s w r := by
  rw [via,show em.rules = emRules ++ rest from rfl]
  simp only [List.mem_append,or_and_right,exists_or,not_rest h,or_false]

private theorem br_via (x : State) (s w) (h : x ≠ .trash) :
    br.Derives x s w ↔ ∃ r ∈ brRules, head r = x ∧ step br s w r := by
  rw [via,show br.rules = brRules ++ rest from rfl]
  simp only [List.mem_append,or_and_right,exists_or,not_rest h,or_false]

private theorem em_emit (b : Bool) (s w) :
    em.Derives (.emit b) s w ↔
      ∃ u, w = .push b :: u ∧ em.Derives .scan s u := by
  rw [em_via _ _ _ (by simp)]
  cases b <;> simp [emRules,head,step,letter]

private theorem br_emit (s w) :
    br.Derives (.emit true) s w ↔
      ∃ u, w = .inc :: u ∧ br.Derives .scan s u := by
  rw [br_via _ _ _ (by simp)]
  simp [brRules,head,step,letter]

private theorem br_start (s w) :
    br.Derives .init s w ↔ br.Derives .scan (none :: s) w := by
  rw [br_via _ _ _ (by simp)]
  simp [brRules,head,step]

private theorem em_cons (f : Flag) (s : List Flag) (a w) :
    em.Derives .scan (f::s) (a::w) ↔
    ((a = .push false ∧ em.Derives .scan (some false :: f :: s) w) ∨
      (a = .push true ∧ em.Derives .scan (some true :: f :: s) w) ∨
      (f = some false ∧ a = .pop false ∧ em.Derives .scan s w) ∨
      (f = some true ∧ a = .pop true ∧ em.Derives .scan s w) ∨
      (a = .inc ∧ em.Derives .scan (f::s) w) ∨
      (a = .dec ∧ em.Derives .scan (f::s) w) ∨
      (a = .zero ∧ em.Derives .scan (f::s) w) ∨
      (f = some false ∧ a = .pop true) ∨
      (f = some true ∧ a = .pop false) ∨
      (f = none ∧ a = .pop false) ∨ (f = none ∧ a = .pop true)) := by
  rw [em_via _ _ _ (by simp)]
  simp [emRules,head,step,em_emit,letter,empty,em_trash,and_assoc,exists_and_left]

private theorem br_cons (f : Flag) (s : List Flag) (a w) :
    br.Derives .scan (f::s) (a::w) ↔
    ((a = .inc ∧ br.Derives .scan (some true :: f :: s) w) ∨
      (f = some true ∧ a = .dec ∧ br.Derives .scan s w) ∨
      (f = none ∧ a = .dec ∧ br.Derives .scan (none :: s) w) ∨
      (f = none ∧ a = .zero ∧ br.Derives .scan (none :: s) w) ∨
      (a = .push false ∧ br.Derives .scan (f::s) w) ∨
      (a = .push true ∧ br.Derives .scan (f::s) w) ∨
      (a = .pop false ∧ br.Derives .scan (f::s) w) ∨
      (a = .pop true ∧ br.Derives .scan (f::s) w) ∨
      (f = some true ∧ a = .zero)) := by
  rw [br_via _ _ _ (by simp)]
  simp [brRules,head,step,br_emit,letter,empty,br_start,br_trash,and_assoc,exists_and_left]

private theorem em_scan (s : List Bool) (w : List Op) :
    em.Derives .scan (stack s) w ↔ runStack s w ≠ some [] := by
  induction w generalizing s with
  | nil =>
    rw [em_via _ _ _ (by simp)]
    cases s with
    | nil => simp [emRules,head,step,stack,runStack,letter,empty,em_emit]
    | cons d t =>
      cases d <;> simp [emRules,head,step,stack,runStack,letter,empty,em_emit]
  | cons a w ih =>
    simp at ih
    cases a <;> try (rename_i b; cases b)
    all_goals cases s with
      | nil =>
        simp [stack,em_cons,runStack]
        all_goals rw [← ih]; rfl
      | cons d t =>
        cases d <;> simp [stack,em_cons,runStack]
        all_goals rw [← ih]; rfl

private theorem br_scan (n : Nat) (w : List Op) :
    br.Derives .scan (count n) w ↔ ¬ (runCounter n w).isSome = true := by
  induction w generalizing n with
  | nil =>
    rw [br_via _ _ _ (by simp)]
    cases n <;> simp [brRules,head,step,runCounter,count,List.replicate_succ,letter,br_emit]
  | cons a w ih =>
    have succ (k : Nat) : count (k+1) = some true :: count k := by
      simp [count,List.replicate_succ]
    have nil : count 0 = [none] := rfl
    simp at ih
    cases a <;> try (rename_i b; cases b)
    all_goals cases n <;> simp [succ,nil,br_cons,runCounter]
    all_goals rw [← ih] <;> simp [succ,nil]

theorem em_iff (w : List Op) :
    em.Generates w ↔ runStack [] w ≠ some [] := by
  change em.Derives .init [] w ↔ _
  rw [em_via _ _ _ (by simp)]
  simp [emRules,head,step]
  exact em_scan [] w

theorem br_iff (w : List Op) :
    br.Generates w ↔ ¬ (runCounter 0 w).isSome = true := by
  change br.Derives .init [] w ↔ _
  rw [br_start]
  exact br_scan 0 w

theorem either_iff (w : List Op) : ¬ Valid w ↔ em.Generates w ∨ br.Generates w := by
  rw [em_iff,br_iff,Valid]
  by_cases e : runStack [] w = some [] <;> simp [e]

end CM.Sync.Paragraph.Reject
