import CM.Surface.Kind
import CM.Surface.Syntax
import CM.Ext.Class

/-!
# A structural alphabet with no payload fields

The tree track records one opening and one closing event per node in
preorder. Definition entries have their own balanced pair because they
can occur inside a list or quote without being a child of a paragraph.
Everything lexical, including each URL, belongs to the raw source track.
-/
namespace CM.Surface
abbrev Edge := Bool × Kind
abbrev Tag := Bool ⊕ Edge
abbrev Letter := Char ⊕ Tag
abbrev Word := List Letter

def source (w : Word) : Chars := w.filterMap Sum.getLeft?

def event : Letter → Option Edge
  | .inr (.inr e) => some e
  | _ => none

def binding : Letter → Option Bool
  | .inr (.inl b) => some b
  | _ => none

def events (w : Word) := w.filterMap event
def bindings (w : Word) := w.filterMap binding

def kinds : List Kind := [
  .definition,.para,.heading,.codeBlock,.thematic,.htmlBlock,.quote,.bulletList,.orderedList,
  .item,.text,.stray,.code,.raw,.softBreak,.hardBreak,.emph,.strong,.link,.reference,.image,.refImage]

noncomputable def alphabet : List Letter :=
  IG.Classes.chars.map Sum.inl ++ [true,false].flatMap fun b =>
    .inr (.inl b) :: kinds.map fun k => .inr (.inr (b,k))

theorem mem_alphabet (a : Letter) : a ∈ alphabet := by
  have bit (b : Bool) : b ∈ [true,false] := by cases b <;> decide
  rcases a with c | (d | ⟨b,k⟩)
  · exact List.mem_append_left _ (List.mem_map_of_mem (IG.Classes.mem_chars c))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,bit d,List.mem_cons_self⟩)
  · have h : k ∈ kinds := by cases k <;> decide
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,bit b,
      List.mem_cons_of_mem _ (List.mem_map_of_mem h)⟩)

def surround (k : Kind) (body : List Edge := []) : List Edge :=
  (true,k) :: body ++ [(false,k)]

def destKind (image : Bool) : Destination → Kind
  | .reference _ => if image then .refImage else .reference
  | .direct _ => if image then .image else .link

mutual
  def leaf : Inline → List Edge
    | .text s => surround (textKind s)
    | .raw _ => surround .raw
    | .code _ => surround .code
    | .softBreak => surround .softBreak
    | .hardBreak => surround .hardBreak
    | .emph xs => surround .emph (leaves xs)
    | .strong xs => surround .strong (leaves xs)
    | .link d xs => surround (destKind false d) (leaves xs)
    | .image d xs => surround (destKind true d) (leaves xs)
  def leaves : List Inline → List Edge
    | [] => []
    | x :: xs => leaf x ++ leaves xs
end

mutual
  def branch : Tree → List Edge
    | .para xs => surround .para (leaves xs)
    | .heading _ xs => surround .heading (leaves xs)
    | .code .. => surround .codeBlock
    | .raw _ => surround .htmlBlock
    | .thematic => surround .thematic
    | .quote ts => surround .quote (outline ts)
    | .list n _ ts => surround (if n.isSome then .orderedList else .bulletList) (items ts)
  def outline : List Tree → List Edge
    | [] => []
    | t :: ts => branch t ++ outline ts
  def items : List (List Tree) → List Edge
    | [] => []
    | ts :: rest => surround .item (outline ts) ++ items rest
end

def defTrack (d : Document) := d.definitions.flatMap fun _ => [true,false]

/-- A specification independent of how the structural events are
anchored. It lets both lower bounds apply to other anchor conventions. -/
structure Faithful (render : Chars → Word) : Prop where
  raw : ∀ xs, source (render xs) = xs
  tree : ∀ xs, events (render xs) = outline (parse (String.mk xs)).trees
  defs : ∀ xs, bindings (render xs) = defTrack (parse (String.mk xs))

def graph (render : Chars → Word) (w : Word) := ∃ xs, w = render xs

end CM.Surface
