import CM.Surface.Machine

/-! One initial stock of unmatched openers and a sequence of transfer rounds. -/
namespace CM.Surface.Machine

def start : List Op := [.push false,.inc]

def step (k l : Nat) : List Op :=
  [.pop false] ++ (List.replicate k [.dec,.push true]).flatten ++
  [.zero] ++ (List.replicate l [.pop true,.inc]).flatten

def loop (n : Nat) (pairs : List (Nat × Nat)) : List Op :=
  (List.replicate n start).flatten ++ pairs.flatMap (fun p => step p.1 p.2)

end CM.Surface.Machine
