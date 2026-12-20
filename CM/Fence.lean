import CM.Block

namespace CM

def ticks (n : Nat) : Chars := List.replicate n '~'

def sample (n m k : Nat) : Chars :=
  ticks n ++ ['\n'] ++ ticks m ++ ['\n'] ++ ticks k ++ ['\n', 'x', '\n']

def FenceSlice (w : Chars) : Prop :=
  ∃ n m k : Nat, w = sample n m k ∧ 3 ≤ n ∧ m < n ∧ n ≤ k

end CM
