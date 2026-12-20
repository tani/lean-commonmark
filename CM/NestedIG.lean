import CM.Indexed
import CM.Nested

/-!
# Eight indexed productions for the raw nested-list language

Each new "+ " prefixes a single push. The rows production copies the
container stack to the current indentation and to all remaining lines.
The only terminating rule for indentation removes the bottom marker.
The terminal alphabet here consists entirely of literal source characters.
-/
namespace CM.NestedIG
open IG

inductive Sym where
  | start | head | grow | rows | pad
  deriving Repr, DecidableEq

inductive Flag where
  | base | mark
  deriving Repr, DecidableEq

abbrev R := IG.Rule Sym Flag Char

def start : R := .push .start .head .base
def item : R := .copy .head [.inr '+', .inr ' ', .inl .grow]
def grow : R := .push .grow .head .mark
def fence : R := .copy .head [.inr '~', .inr '~', .inr '~', .inr '\n', .inl .rows]
def more : R := .copy .rows [.inl .pad, .inr 'x', .inr '\n', .inl .rows]
def last : R := .copy .rows [.inl .pad, .inr 'y', .inr '\n']
def indent : R := .pop .pad .mark [.inr ' ', .inr ' ', .inl .pad]
def stop : R := .pop .pad .base []

def grammar : Grammar Sym Flag Char where
  start := .start
  rules := [start, item, grow, fence, more, last, indent, stop]

private def spaces (n : Nat) : Chars := List.replicate (2*n) ' '

private theorem spaces_succ (n : Nat) :
    spaces (n+1) = ' ' :: ' ' :: spaces n := by
  simp [spaces, Nat.mul_succ, List.replicate_succ]

private def body (n : Nat) : Nat → Chars
  | 0 => spaces n ++ ['y','\n']
  | k+1 => spaces n ++ 'x' :: '\n' :: body n k

private def spell (h i k : Nat) : Chars :=
  Nested.header i ++ '\n' :: body (h+i) k

private theorem spell_succ (h i k : Nat) :
    spell h (i+1) k = '+' :: ' ' :: spell (h+1) i k := by
  simp [spell, Nested.header, Nested.marks, show h + (i+1) = h+1+i by omega]

private theorem spell_eq (n k : Nat) :
    spell 0 n k = Nested.source n (List.replicate k (2*n)) (2*n) := by
  have eq : body n k =
      (List.replicate k (2*n)).flatMap (fun m => Nested.row m 'x' ++ ['\n']) ++
         (Nested.row (2*n) 'y' ++ ['\n']) := by
    induction k with
    | zero => simp [body, spaces, Nested.row]
    | succ k ih => simp [body, ih, List.replicate_succ, spaces, Nested.row]
  simp [spell, eq, Nested.source]

private def height : List Flag → Nat
  | [] | .base :: _ => 0
  | .mark :: s => height s + 1

private def meaning : Sym → Nat → Chars → Prop
  | .start, _, w => Nested.Raw w
  | .head, h, w => ∃ i k, w = spell h i k
  | .grow, h, w => ∃ i k, w = spell (h+1) i k
  | .rows, h, w => ∃ k, w = body h k
  | .pad, h, w => w = spaces h

private def sequence (h : Nat) : Form Sym Char → Chars → Prop
  | [], w => w = []
  | .inr a :: rhs, w => ∃ v, w = a :: v ∧ sequence h rhs v
  | .inl x :: rhs, w =>
      ∃ u v, w = u ++ v ∧ meaning x h u ∧ sequence h rhs v

private theorem copy_sound {x rhs h w}
    (mem : IG.Rule.copy x rhs ∈ grammar.rules) (q : sequence h rhs w) :
    meaning x h w := by
  simp [grammar, start, item, grow, fence, more, last, indent, stop] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [sequence, meaning] at q
  · obtain ⟨_,rfl,_,rfl,_,_,rfl,⟨i,k,rfl⟩,rfl⟩ := q
    exact ⟨i+1,k,by simp [spell_succ]⟩
  · obtain ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,_,rfl,⟨k,rfl⟩,rfl⟩ := q
    exact ⟨0,k,by rw [List.append_nil]; rfl⟩
  · obtain ⟨_,_,rfl,rfl,_,rfl,_,rfl,_,_,rfl,⟨k,rfl⟩,rfl⟩ := q
    exact ⟨k+1,by simp [body]⟩
  · obtain ⟨_,_,rfl,rfl,_,rfl,_,rfl,rfl⟩ := q
    exact ⟨0,rfl⟩

theorem sound {w} (d : grammar.Generates w) : Nested.Raw w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s u _ => meaning x (height s) u)
    (motive_2 := fun s rhs u _ => sequence (height s) rhs u)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s u mem _ ih; exact copy_sound mem ih
  · intro x y f s u mem _ ih
    simp [grammar, start, item, grow, fence, more, last, indent, stop] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨i,k,rfl⟩ := ih
      exact ⟨i,k,spell_eq i k⟩
    · exact ih
  · intro x f rhs s u mem _ ih
    simp [grammar, start, item, grow, fence, more, last, indent, stop] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · simp only [sequence, meaning] at ih
      obtain ⟨_,rfl,_,rfl,_,_,rfl,rfl,rfl⟩ := ih
      simp [meaning, height, spaces_succ]
    · exact ih
  · intro; rfl
  · intro _ _ _ _ _ ih; exact ⟨_,rfl,ih⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂; exact ⟨_,_,rfl,ih₁,ih₂⟩

private def stack : Nat → List Flag
  | 0 => [.base]
  | n+1 => .mark :: stack n

def padCert : Nat → List R
  | 0 => [stop]
  | n+1 => indent :: padCert n

def rowsCert (n : Nat) : Nat → List R
  | 0 => last :: padCert n
  | k+1 => more :: (padCert n ++ rowsCert n k)

def headCert (h : Nat) : Nat → Nat → List R
  | 0, k => fence :: rowsCert h k
  | i+1, k => item :: grow :: headCert (h+1) i k

/-- A preorder derivation with n list levels and k x-lines. -/
def cert (n k : Nat) : List R := start :: headCert 0 n k

private theorem pad_check (n : Nat) (p : List R)
    (q : Grammar.Pending Sym Flag Char) (w : Chars) :
    grammar.checkFrom (padCert n ++ p) (.inl (.pad,stack n) :: q) (spaces n ++ w) =
      grammar.checkFrom p q w := by
  induction n with
  | zero =>
    simp [padCert, stop, stack, spaces, Grammar.checkFrom, Grammar.checkFromBy,
      grammar, Grammar.instantiate]
  | succ n ih =>
    simpa [padCert, indent, stack, spaces_succ, Grammar.checkFrom, Grammar.checkFromBy,
      grammar, Grammar.instantiate] using ih

private theorem rows_check (n k : Nat) :
    grammar.checkFrom (rowsCert n k) [.inl (.rows,stack n)] (body n k) = true := by
  induction k with
  | zero =>
    rw [rowsCert, body, last, Grammar.checkFrom, Grammar.checkFromBy.eq_3]
    change grammar.checkFrom (padCert n) [.inl (.pad,stack n), .inr 'y', .inr '\n']
      (spaces n ++ _) = true
    rw [← List.append_nil (padCert n), pad_check]
    simp [Grammar.checkFrom, Grammar.checkFromBy]
  | succ k ih =>
    rw [rowsCert, body, more, Grammar.checkFrom, Grammar.checkFromBy.eq_3]
    change grammar.checkFrom (padCert n ++ rowsCert n k)
      [.inl (.pad,stack n), .inr 'x', .inr '\n', .inl (.rows,stack n)]
      (spaces n ++ _) = true
    rw [pad_check]
    simpa [Grammar.checkFrom, Grammar.checkFromBy] using ih

private theorem head_check (h i k : Nat) :
    grammar.checkFrom (headCert h i k) [.inl (.head,stack h)] (spell h i k) = true := by
  induction i generalizing h with
  | zero =>
    rw [headCert, fence, Grammar.checkFrom, Grammar.checkFromBy.eq_3]
    change grammar.checkFrom (rowsCert h k)
      [.inr '~', .inr '~', .inr '~', .inr '\n', .inl (.rows,stack h)]
      ('~' :: '~' :: '~' :: '\n' :: body h k) = true
    simpa [Grammar.checkFrom, Grammar.checkFromBy] using rows_check h k
  | succ i ih =>
    rw [headCert, item, spell_succ, Grammar.checkFrom, Grammar.checkFromBy.eq_3]
    change grammar.checkFrom (grow :: headCert (h+1) i k)
      [.inr '+', .inr ' ', .inl (.grow,stack h)]
      ('+' :: ' ' :: spell (h+1) i k) = true
    simpa [Grammar.checkFrom, Grammar.checkFromBy, grammar, grow, stack] using ih (h+1)

theorem cert_valid (n k : Nat) :
    grammar.check (cert n k) (Nested.source n (List.replicate k (2*n)) (2*n)) = true := by
  rw [← spell_eq, cert, start, Grammar.check, Grammar.checkFrom, Grammar.checkFromBy.eq_4]
  exact head_check 0 n k

theorem complete {w} : Nested.Raw w → grammar.Generates w := by
  rintro ⟨n,k,rfl⟩
  exact grammar.check_sound (cert_valid n k)

theorem raw_iff (w : Chars) : grammar.Generates w ↔ Nested.Raw w :=
  ⟨sound, complete⟩

end CM.NestedIG
