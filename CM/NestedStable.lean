import CM.Nested

/-! Later siblings can change a pending list's tightness and extend its
item vector. Neither operation changes the first item. The result is
parameterized by the final environment used when resolving the forest. -/
namespace CM.Nested
open BlockGrammar

private theorem keepHead {x : Tree} {xs : List Tree} {s : String}
    (ys : List Tree) (h : FirstCode (x :: xs) s) : FirstCode (x :: ys) s := by
  cases h with
  | found => exact .found
  | down child => exact .down child

private theorem keepAppend {xs : Document} {s : String} (ys : List Tree)
    (h : FirstCode xs s) : FirstCode (xs ++ ys) s := by
  cases h with
  | found => exact .found
  | down child => exact .down child

private theorem mergeItem (pre : Document) (start : Option Nat) (t u : Bool)
    (items : List Document) (body : Document) (s : String)
    (h : FirstCode (pre ++ [.list start t items]) s) :
    FirstCode (pre ++ [.list start u (items ++ [body])]) s := by
  cases pre with
  | cons x xs => exact keepHead _ h
  | nil =>
    rw [List.nil_append] at h ⊢
    cases h with
    | down child => exact .down child

private def Good (refs : Refs) (s : String) (seq : Sequence) :=
  FirstCode (seq.finish.reverse.map (resolveBlock (inlines refs))) s

private theorem addGood {refs : Refs} {s : String} {seq : Sequence}
    (h : Good refs s seq) (node : Option Block) : Good refs s (seq.add node) := by
  cases node with
  | none => exact h
  | some b =>
    change FirstCode ((b :: seq.finish).reverse.map _) s
    rw [List.reverse_cons, List.map_append]
    exact keepAppend _ h

private theorem itemGood {refs : Refs} {s : String} {seq : Sequence}
    (h : Good refs s seq) (m : Marker) (body : Sequence) :
    Good refs s (seq.item m body) := by
  have fresh (bs : List Block) : Good refs s (Sequence.item.fresh seq m body bs) := by
    change FirstCode ((Block.list m.start (!body.separated) [bs] :: seq.finish).reverse.map _) s
    rw [List.reverse_cons, List.map_append]
    exact keepAppend _ h
  unfold Sequence.item
  dsimp only
  split
  · split
    · unfold Good at *
      rename_i b hb _
      simp only [Sequence.finish, hb, List.reverse_cons, List.map_append, List.map_singleton,
        resolveBlock] at h ⊢
      exact mergeItem _ _ _ _ _ _ _ h
    · exact fresh _
  · exact fresh _

private def PreservesFirst (refs : Refs) (s : String) : Instruction → Prop
  | .stop => True
  | .advance next => Good refs s next.seq
  | .push _ resume => ∀ child, Good refs s (resume child).seq

private theorem literalGood {refs : Refs} {s : String} {c : Cursor}
    (h : Good refs s c.seq) (kind : Literal) (src : Source) (path : Path) (l : Line) :
    PreservesFirst refs s (emitLiteral kind src path l c) := by
  unfold emitLiteral
  split
  exact addGood h _

private theorem instructionGood (src : Source) (input : Input) (c : Cursor)
    {refs : Refs} {s : String} (h : Good refs s c.seq) :
    PreservesFirst refs s (instruction src input c) := by
  unfold instruction
  split
  · trivial
  · dsimp only
    split
    · trivial
    · split
      · split
        · trivial
        · split <;> exact h
      · intro child; exact addGood h _
      · intro child; exact itemGood h _ _
      · exact addGood h _
      · exact addGood h _
      · exact literalGood h _ _ _ _
      · exact literalGood h _ _ _ _
      · exact literalGood h _ _ _ _
      · exact addGood h _
      · exact addGood h _

private theorem driveGood (src : Source) (input : Input)
    (descend : Input → Cursor → Cursor) (fuel : Nat) (c : Cursor)
    {refs : Refs} {s : String} (h : Good refs s c.seq) :
    Good refs s (drive src input descend fuel c).seq := by
  induction fuel generalizing c with
  | zero => exact h
  | succ n ih =>
    have h' := instructionGood src input c h
    rw [drive]
    cases eq : instruction src input c with
    | stop => exact h
    | advance next =>
      rw [eq] at h'
      exact ih next h'
    | push child resume =>
      rw [eq] at h'
      exact ih _ (h' _)

theorem item_stable (src : Source) (input : Input) (descend : Input → Cursor → Cursor)
    (fuel : Nat) (m : Marker) (body : Cursor) (refs : Refs) (s : String)
    (h : FirstCode (body.seq.finish.reverse.map (resolveBlock (inlines refs))) s) :
    FirstCode ((drive src input descend fuel
      ⟨(Sequence.mk [] none false false false).item m body.seq,body.pos,body.refs⟩).seq.finish.reverse.map
        (resolveBlock (inlines refs))) s := by
  apply driveGood
  change FirstCode ([Block.list m.start (!body.seq.separated) [body.seq.finish.reverse]].map
    (resolveBlock (inlines refs))) s
  rw [List.map_singleton, resolveBlock, List.map_singleton]
  exact .down h

end CM.Nested
