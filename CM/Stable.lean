import CM.Block

/-! Irreversibility of completed block prefixes. A pending list can still
acquire another item, so this statement intentionally excludes it. -/
namespace CM.BlockGrammar

theorem finish_suffix (s : Sequence) : s.done <:+ s.finish := by
  unfold Sequence.finish
  split
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

theorem add_suffix (s : Sequence) (node : Option Block) :
    s.done <:+ (s.add node).done := by
  cases node with
  | none => exact finish_suffix s
  | some b => exact (finish_suffix s).trans (List.suffix_cons b _)

theorem item_suffix (s : Sequence) (m : Marker) (body : Sequence) :
    s.done <:+ (s.item m body).done := by
  unfold Sequence.item
  dsimp only
  split
  · split
    · exact List.suffix_refl _
    · exact finish_suffix s
  · exact finish_suffix s

/-- Continuations are quantified over all possible results from a child. -/
def Preserves (s : Sequence) : Instruction → Prop
  | .stop => True
  | .advance next => s.done <:+ next.seq.done
  | .push _ resume => ∀ child, s.done <:+ (resume child).seq.done

theorem literal_preserves (kind : Literal) (src : Source) (path : Path) (l : Line) (c : Cursor) :
    Preserves c.seq (emitLiteral kind src path l c) := by
  unfold emitLiteral
  split
  exact add_suffix _ _

theorem instruction_preserves (src : Source) (input : Input) (c : Cursor) :
    Preserves c.seq (instruction src input c) := by
  unfold instruction
  split
  · trivial
  · dsimp only
    split
    · trivial
    · split
      · split
        · trivial
        · split <;> exact List.suffix_refl _
      · intro child; exact add_suffix _ _
      · intro child; exact item_suffix _ _ _
      · exact add_suffix _ _
      · exact add_suffix _ _
      · exact literal_preserves _ _ _ _ _
      · exact literal_preserves _ _ _ _ _
      · exact literal_preserves _ _ _ _ _
      · exact add_suffix _ _
      · exact add_suffix _ _

theorem drive_suffix (src : Source) (input : Input) (descend : Input → Cursor → Cursor)
    (n : Nat) (c : Cursor) : c.seq.done <:+ (drive src input descend n c).seq.done := by
  induction n generalizing c with
  | zero => exact List.suffix_refl _
  | succ n ih =>
    have p := instruction_preserves src input c
    rw [drive]
    cases eq : instruction src input c with
    | stop => exact List.suffix_refl _
    | advance next =>
      rw [eq] at p
      exact List.IsSuffix.trans p (ih next)
    | push child resume =>
      rw [eq] at p
      exact List.IsSuffix.trans (p _) (ih _)

theorem drive_prefix (src : Source) (input : Input) (descend : Input → Cursor → Cursor)
    (n : Nat) (c : Cursor) :
    c.seq.done.reverse <+: (drive src input descend n c).seq.finish.reverse :=
  ((drive_suffix src input descend n c).trans (finish_suffix _)).reverse

theorem stable (src : Source) (input : Input) (descend : Input → Cursor → Cursor)
    (n : Nat) (c : Cursor) (b : Block) (h : c.seq.done.reverse.head? = some b) :
    (drive src input descend n c).seq.finish.reverse.head? = some b := by
  obtain ⟨tail, eq⟩ := drive_prefix src input descend n c
  rw [← eq, List.head?_append, h]
  rfl

end CM.BlockGrammar
