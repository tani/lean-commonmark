import CM.Fence

namespace CM.Multi

def source (n : Nat) (ms : List Nat) : Chars :=
  ticks n ++ ['\n'] ++ ms.flatMap (fun m => ticks m ++ ['\n']) ++ ['x','\n']

def tagged (n : Nat) (ms : List Nat) : Chars :=
  List.replicate n 'a' ++ ms.flatMap (fun m => List.replicate m 'b' ++ ['c'])

def Raw (w : Chars) : Prop :=
  ∃ n ms, w = source n ms ∧ 3 ≤ n ∧ ∀ m ∈ ms, m < n

def Tagged (w : Chars) : Prop :=
  ∃ n ms, w = tagged n ms ∧ 3 ≤ n ∧ ∀ m ∈ ms, m < n

end CM.Multi
