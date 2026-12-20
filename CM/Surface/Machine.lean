import CM.Base

/-! The stack is the sequence of unmatched emphasis openers. The other
register counts outstanding left brackets, with saturating subtraction. -/
namespace CM.Surface.Machine

inductive Op where
  | push (c : Bool)
  | pop (c : Bool)
  | inc | dec | zero
  deriving Repr, DecidableEq

def runStack (s : List Bool) : List Op → Option (List Bool)
  | [] => some s
  | .push c :: w => runStack (c :: s) w
  | .pop c :: w => if s.head? = some c then runStack s.tail w else none
  | _ :: w => runStack s w

def runCounter (n : Nat) : List Op → Option Nat
  | [] => some n
  | .inc :: w => runCounter (n+1) w
  | .dec :: w => runCounter (n-1) w
  | .zero :: w => if n = 0 then runCounter 0 w else none
  | _ :: w => runCounter n w

def Valid (w : List Op) : Prop :=
  runStack [] w = some [] ∧ (runCounter 0 w).isSome = true

end CM.Surface.Machine
