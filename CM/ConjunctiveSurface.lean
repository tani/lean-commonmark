import CM.Conjunctive
import CM.Surface

namespace CM.CIG.Paragraph
open Surface Surface.Machine

inductive Name where
  | start | emphasis | brackets
  deriving Repr, DecidableEq
inductive Flag where
  | base | mark (b : Bool) | tick
  deriving Repr, DecidableEq
open Name Flag
abbrev Rule := Expr Name Flag Op
local infixr:55 " ⋎ " => Expr.alt

def emphRules : Rule :=
  let e : Rule := .call emphasis
  .pop base .eps ⋎
  .read (.push false) (.push (.mark false) e) ⋎
  .read (.push true) (.push (.mark true) e) ⋎
  .read (.pop false) (.pop (.mark false) e) ⋎
  .read (.pop true) (.pop (.mark true) e) ⋎
  .read .inc e ⋎ .read .dec e ⋎ .read .zero e

def bracketRules : Rule :=
  let b : Rule := .call brackets
  let empty : Rule := .pop base (.push base b)
  .eps ⋎
  .read .inc (.push tick b) ⋎
  .read .dec (.pop tick b ⋎ empty) ⋎
  .read .zero empty ⋎
  .read (.push false) b ⋎ .read (.push true) b ⋎
  .read (.pop false) b ⋎ .read (.pop true) b

def grammar : Grammar Name Flag Op where
  names := [start,emphasis,brackets]
  complete := by intro x; cases x <;> simp
  start := start
  rhs
    | .start => .push base (.both (.call emphasis) (.call brackets))
    | .emphasis => emphRules
    | .brackets => bracketRules

def stack (s : List Bool) := s.map Flag.mark ++ [base]
def count (n : Nat) := List.replicate n tick ++ [base]

theorem emphasis_iff (w : List Op) (s : List Bool) :
    Derives grammar (.call emphasis) (stack s) w ↔ runStack s w = some [] := by
  induction w generalizing s with
  | nil =>
    rw [unfold_call]
    cases s <;> simp [grammar,emphRules,stack,runStack]
  | cons a w ih =>
    rw [unfold_call]
    change Derives grammar emphRules _ _ ↔ _
    have eq (c : Bool) (t : List Bool) : stack (c::t) = Flag.mark c :: stack t := rfl
    have nil : stack [] = [base] := rfl
    have no (o : Op) : ¬ Derives grammar (.pop base .eps) (stack s) (o :: w) := by
      cases s <;> simp [stack]
    cases a with
    | push c => cases c <;> simp [emphRules,runStack,← eq,ih,no]
    | pop c =>
      cases c <;> cases s with
      | nil => simp [emphRules,runStack,nil]
      | cons d t => cases d <;> simp [emphRules,runStack,eq,ih]
    | _ => simp [emphRules,runStack,ih,no]

theorem brackets_iff (w : List Op) (n : Nat) :
    Derives grammar (.call brackets) (count n) w ↔ (runCounter n w).isSome = true := by
  induction w generalizing n with
  | nil =>
    rw [unfold_call]
    simp [grammar,bracketRules,runCounter]
  | cons a w ih =>
    rw [unfold_call]
    change Derives grammar bracketRules _ _ ↔ _
    have eq (k : Nat) : count (k+1) = tick :: count k := by simp [count,List.replicate_succ]
    have nil : count 0 = [base] := rfl
    have bot := ih 0
    rw [nil] at bot
    cases a with
    | push c | pop c => cases c <;> simp [bracketRules,runCounter,ih]
    | inc => simp [bracketRules,runCounter,← eq,ih]
    | dec | zero => cases n <;> simp [bracketRules,runCounter,eq,nil,bot,ih]

theorem generates_iff (w : List Op) : grammar.Generates w ↔ Valid w := by
  rw [Grammar.Generates,unfold_call]
  change Derives grammar (.push base (.both (.call emphasis) (.call brackets))) [] w ↔ _
  rw [push,both]
  exact and_congr (emphasis_iff w []) (brackets_iff w 0)

theorem parser_iff (w : List Op) :
    grammar.Generates w ↔ plain (CM.parse (String.mk (program w))) = true :=
  (generates_iff w).trans (plain_iff w).symm

theorem annotation_iff (w : List Op) :
    grammar.Generates w ↔ observer.slice Sum.getLeft? language (program w) :=
  (generates_iff w).trans (faithful.machine w).symm

theorem separation : Conjunctive Valid ∧ ¬ IG.Indexed Valid :=
  ⟨⟨_,_,grammar,generates_iff⟩,valid_not_indexed⟩

end CM.CIG.Paragraph
