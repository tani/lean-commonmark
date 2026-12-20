import CM.MultiView

/-! A second regular slice. Every opening list marker is a plus and
a space. A first-line fence inside n nested items strips 2n columns
of indentation from each later nonblank line. -/
namespace CM.Nested
open BlockGrammar

def marks : Nat → Chars
  | 0 => []
  | n+1 => '+' :: ' ' :: marks n

def header (n : Nat) : Chars := marks n ++ ticks 3
def row (m : Nat) (c : Char) : Chars := List.replicate m ' ' ++ [c]
def source (n : Nat) (ms : List Nat) (j : Nat) : Chars :=
  header n ++ ['\n'] ++ ms.flatMap (fun m => row m 'x' ++ ['\n']) ++ row j 'y' ++ ['\n']
def lines (n : Nat) (ms : List Nat) (j : Nat) : Source :=
  (header n :: (ms.map (fun m => row m 'x') ++ [row j 'y'])).toArray
def path (n : Nat) : Path := (List.replicate n (Frame.item 2)).toArray

def text (n : Nat) (ms : List Nat) (j : Nat) : String :=
  String.join (literalBody (.fence (fHeader 3)) (lines n ms j) (path n) 0
    ⟨ticks 3, 2*n⟩ (ms.length+1) 1 #[]).1.toList

def Clean (s : String) : Prop := 'y' ∈ s.toList ∧ ' ' ∉ s.toList

/-- Follow first list items until the first non-list node. -/
inductive FirstCode : Document → String → Prop where
  | found {info body ts} : FirstCode (.code info body :: ts) body
  | down {start tight item items ts s} : FirstCode item s →
      FirstCode (.list start tight (item :: items) :: ts) s

def Query (w : Chars) : Prop := ∃ s, FirstCode (CM.parse (String.mk w)) s ∧ Clean s

def Shape (w : Chars) : Prop := ∃ n ms j, w = source n ms j
def Raw (w : Chars) : Prop := ∃ n k, w = source n (List.replicate k (2*n)) (2*n)

end CM.Nested
