import CM.SpanIG

def test (src : String) : IO Unit := do
  let some (xs,_) := CM.SpanIG.parse {} src | throw (IO.userError s!"Rejected {repr src}")
  unless xs == CM.inlines {} src do
    throw (IO.userError s!"Mismatch {repr src}")

def run (n : Nat) := String.mk (List.replicate n '\x60')

def main : IO Unit := do
  for n in [1:17] do
    for m in [0:25] do
      test (run n ++ "あ" ++ run m ++ "y" ++ run n)
  for n in [1,2,4,8,16,32,64,128,256,512] do
    test (run n ++ "z" ++ run (n+1) ++ "x" ++ run (n-1) ++ "y" ++ run n)
  let alphabet := "a<>[]()&;!_*`\\\t\n :あ".toList
  for a in alphabet do
    for b in alphabet do
      for c in alphabet do
        test (String.mk [a,b,c])
  IO.println s!"passed {400+10+alphabet.length^3} inline tests"
