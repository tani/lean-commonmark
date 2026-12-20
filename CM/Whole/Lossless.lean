import CM.Whole.Code
import CM.Ext.Class

/-!
# Unique decoding

Each syntax field can be cancelled in front of arbitrary, possibly
different continuations. This proves the stronger prefix-code property
for nested documents without inspecting the source or calling the parser.
-/
namespace CM.Whole
open Event

/-- Finite control tags have no string or number payload. -/
def tags : List Tag :=
  [.doc,.stop,.bit0,.bit1,.absent,.present,.tight,.loose,
   .tree,.treesEnd,.item,.itemsEnd,.span,.spansEnd,
   .para,.heading,.thematic,.code,.raw,.quote,.list,
   .text,.monospace,.inlineHtml,.softBreak,.hardBreak,.emph,.strong,.link,.image]

/-- A finite cover for both source letters and syntax events. The
enumerations do not occur in the encoder or the executable parser. -/
noncomputable def alphabet : List Sym :=
  IG.Classes.chars.map Sum.inl ++
  IG.Classes.chars.map (fun c => Sum.inr (glyph c)) ++
  tags.map (fun t => Sum.inr (tag t))

theorem mem_alphabet (s : Sym) : s ∈ alphabet := by
  rcases s with c | (t | c)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (IG.Classes.mem_chars c)))
  · have h : t ∈ tags := by cases t <;> decide
    exact List.mem_append_right _ (List.mem_map_of_mem h)
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (IG.Classes.mem_chars c)))

private theorem glyphs_cancel (xs ys : Chars) (u v : Tape) :
    xs.map glyph ++ tag .stop :: u = ys.map glyph ++ tag .stop :: v ↔
      xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [ih,and_assoc]

theorem string_cancel (s t : String) (u v : Tape) :
    string s ++ u = string t ++ v ↔ s = t ∧ u = v := by
  cases s; cases t
  simp [string,glyphs_cancel]

theorem number_cancel (n m : Nat) (u v : Tape) :
    number n ++ u = number m ++ v ↔ n = m ∧ u = v := by
  cases n with
  | zero =>
    cases m with
    | zero => simp [number]
    | succ m => rw [number,number]; split <;> simp
  | succ n =>
    cases m with
    | zero => rw [number,number]; split <;> simp
    | succ m =>
      rw [number,number,List.cons_append,List.cons_append,List.cons.injEq,
        number_cancel (n/2) (m/2)]
      split <;> split <;> simp <;> omega
termination_by n
decreasing_by omega

theorem initial_cancel (x y : Option Nat) (u v : Tape) :
    initial x ++ u = initial y ++ v ↔ x = y ∧ u = v := by
  cases x <;> cases y <;> simp [initial,number_cancel]

theorem destination_cancel (x y : Target) (u v : Tape) :
    destination x ++ u = destination y ++ v ↔ x = y ∧ u = v := by
  cases x; cases y
  simp [destination,string_cancel,and_assoc]

mutual
  theorem leaf_cancel (x y : Inline) (u v : Tape) :
      leaf x ++ u = leaf y ++ v ↔ x = y ∧ u = v := by
    cases x <;> cases y <;> simp [leaf,string_cancel,destination_cancel,and_assoc]
    all_goals rw [spans_cancel] <;> simp
  termination_by sizeOf x

  theorem spans_cancel (x y : List Inline) (u v : Tape) :
      spans x ++ u = spans y ++ v ↔ x = y ∧ u = v := by
    cases x <;> cases y <;> simp [spans,and_assoc]
    rw [leaf_cancel,spans_cancel]
  termination_by sizeOf x
end

mutual
  theorem block_cancel (x y : Tree) (u v : Tape) :
      block x ++ u = block y ++ v ↔ x = y ∧ u = v := by
    cases x <;> cases y <;>
      simp [block,spans_cancel,number_cancel,string_cancel,initial_cancel,and_assoc]
    · rw [blocks_cancel]
    rw [items_cancel]
    split <;> split <;> simp_all [and_assoc]
  termination_by sizeOf x

  theorem blocks_cancel (x y : Document) (u v : Tape) :
      blocks x ++ u = blocks y ++ v ↔ x = y ∧ u = v := by
    cases x <;> cases y <;> simp [blocks,and_assoc]
    rw [block_cancel,blocks_cancel]
  termination_by sizeOf x

  theorem items_cancel (x y : List Document) (u v : Tape) :
      items x ++ u = items y ++ v ↔ x = y ∧ u = v := by
    cases x <;> cases y <;> simp [items,and_assoc]
    rw [blocks_cancel,items_cancel]
  termination_by sizeOf x
end

theorem encode_inj {xs ys : Chars} {d e : Document} (h : encode xs d = encode ys e) :
    xs = ys ∧ d = e := by
  have he := congrArg (List.filterMap sourceLetter) h
  rw [project,project] at he
  subst ys
  refine ⟨rfl,?_⟩
  have body := List.append_cancel_left (show _ ++ _ = _ ++ _ from h)
  have inj : ∀ t : Tape, (t.map (Sum.inr : Event → Sym)).filterMap Sum.getRight? = t := by
    intro t
    induction t <;> simp_all
  have eq := congrArg (List.filterMap Sum.getRight?) body
  rw [inj,inj,List.cons.injEq] at eq
  exact ((blocks_cancel d e [] []).mp (by simpa using eq.2)).1

end CM.Whole
