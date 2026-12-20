import CM.Whole.Graph
import CM.Whole.Filter
import CM.Whole.DyckGrammar
import CM.Ext.Language

/-!
# A regular restriction and a letter projection

Keep inputs of the fixed reference template and documents with a single
paragraph. Read the parentheses carried by the resolved AST, replacing the
two literal spaces between links with separators. Neither the test nor the
projection checks balancedness, link identity, or equality of copies.
-/
namespace CM.Whole
open Event IG

def shape : Event → Option Tag
  | .tag .tree => some .tree
  | .tag .para => some .para
  | .tag .code | .tag .quote | .tag .list | .tag .heading
  | .tag .thematic | .tag .raw => some .stop
  | _ => none

def blockLetter : Sym → Option Tag
  | .inl _ => none
  | .inr e => shape e

private theorem string_empty (s : String) : (string s).filterMap shape = [] := by
  have h (cs : Chars) : (cs.map glyph).filterMap shape = [] := by
    induction cs <;> simp_all [shape]
  simp [string,h,shape]

mutual
  private theorem leaf_empty (x : Inline) : (leaf x).filterMap shape = [] := by
    cases x <;> simp only [leaf,List.filterMap_cons,shape,List.filterMap_append,destination,
      string_empty, List.append_nil]
    all_goals first | rfl | apply spans_empty

  private theorem spans_empty (xs : List Inline) : (spans xs).filterMap shape = [] := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [spans,List.filterMap_cons,shape,List.filterMap_append,leaf_empty x,
        spans_empty xs,List.append_nil]
end

private theorem blocks_empty (ts : Document) :
    (blocks ts).filterMap shape = [] ↔ ts = [] := by
  cases ts <;> simp [blocks,shape]

private theorem blocks_shape (ts : Document) :
    (blocks ts).filterMap shape = [.tree,.para] ↔ ∃ xs, ts = [.para xs] := by
  cases ts with
  | nil => simp [blocks,shape]
  | cons t ts =>
    cases t <;> simp only [blocks,block,List.cons_append,List.filterMap_cons,shape,List.filterMap_append,spans_empty,List.nil_append,List.cons.injEq,blocks_empty] <;> simp

def oneParagraph : Probe Sym Bool :=
  Probe.pull blockLetter (Probe.requirePrefix [.tree,.para] .done)

theorem paragraph_iff (xs : Chars) (d : Document) :
    oneParagraph.run (encode xs d) = true ↔ ∃ content, d = [.para content] := by
  have left (u : Chars) : (u.map Sum.inl).filterMap blockLetter = [] := by
    induction u <;> simp_all [blockLetter]
  change (Probe.requirePrefix [Tag.tree,.para] .done).run
    ((encode xs d).filterMap blockLetter) = true ↔ _
  rw [Probe.prefix_iff,encode,List.filterMap_append,left,List.nil_append,List.filterMap_map]
  change (∃ u, (blocks d).filterMap shape = [Tag.tree,.para] ++ u ∧ u.isEmpty = true) ↔ _
  simp [List.isEmpty_iff,blocks_shape]

def gate : Probe Sym Bool :=
  (template.pull sourceLetter).conj oneParagraph

theorem gate_iff (xs : Chars) (d : Document) :
    gate.run (encode xs d) = true ↔
      (∃ w, Parens w ∧ xs = candidate w) ∧ (∃ content, d = [.para content]) := by
  change (template.run ((encode xs d).filterMap sourceLetter) && oneParagraph.run (encode xs d)) =
    true ↔ _
  rw [Bool.and_eq_true,project,paragraph_iff,template_iff]

def keep (c : Char) : Chars :=
  if paren c then [c] else if c = ' ' then ['#'] else []

def output : Sym → Chars
  | .inr (.glyph c) => keep c
  | _ => []

def triple (w : Chars) : Chars := w ++ '#' :: (w ++ '#' :: w)

def copies (v : Chars) : Prop := ∃ w, DyckTree w ∧ v = triple w

def projection (L : Lang Sym) (v : Chars) : Prop :=
  ∃ t, (L t ∧ gate.run t = true) ∧ t.flatMap output = v

theorem projection_indexed {L : Lang Sym} (h : Indexed L) : Indexed (projection L) :=
  (h.filter gate).emit output

theorem output_target (w : Chars) (hw : Parens w) :
    ((destination (target w)).map Sum.inr).flatMap output = w := by
  have h : ((w.map glyph).map Sum.inr).flatMap output = w := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      have e : keep c = [c] := by
        simp only [keep,show paren c = true by simpa [paren] using hw c (by simp),if_true]
      rw [List.map_cons,List.map_cons,List.flatMap_cons,output,e,ih (fun a ha => hw a (by simp [ha]))]
      rfl
  unfold destination target string
  simp only [List.append_assoc]
  change ((glyph 'p' :: (w.map glyph ++ [tag .stop,tag .stop])).map Sum.inr).flatMap output = w
  rw [List.map_cons,List.flatMap_cons,List.map_append,List.flatMap_append,h]
  change [] ++ (w ++ []) = w
  simp

end CM.Whole
