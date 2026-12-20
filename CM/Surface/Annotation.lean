import CM.Surface.Weave
import CM.Surface.InlineSpans
import CM.Surface.BlockSpans
import CM.Surface.Interpret

/-! Canonical source annotation and late evaluation. Only structure and
positions are serialized. Neither target strings nor copies of the text
of inline or block nodes appear on the structural tracks. -/
namespace CM.Surface

def positions (s : String) (d : Document) : Positions :=
  blockSpans (inlineSpans (presence d.definitions)) s

def annotate (xs : Chars) : Word :=
  let s := String.mk xs
  let d := parse s
  encode xs d (positions s d)

def language : Word → Prop := graph annotate

theorem faithful : Faithful annotate :=
  ⟨fun _ => erase ..,fun _ => events_encode ..,fun _ => bindings_encode ..⟩

theorem source_annotate (xs : Chars) : source (annotate xs) = xs := faithful.raw xs

theorem events_annotate (xs : Chars) :
    events (annotate xs) = outline (parse (String.mk xs)).trees := faithful.tree xs

theorem bindings_annotate (xs : Chars) :
    bindings (annotate xs) = defTrack (parse (String.mk xs)) := faithful.defs xs

theorem unique (xs : Chars) :
    ∃ w, language w ∧ source w = xs ∧
      ∀ v, language v → source v = xs → v = w := by
  refine ⟨_,⟨xs,rfl⟩,source_annotate xs,?_⟩
  rintro _ ⟨ys,rfl⟩ h
  rw [source_annotate] at h
  rw [h]

/-- Validation can recover the syntax object as well as the input.
This checker replays syntax. The interpreter consumes only the object. -/
def check (w : Word) : Option Document :=
  let xs := source w
  let d := parse (String.mk xs)
  if w = encode xs d (positions (String.mk xs) d) then some d else none

theorem check_iff (w : Word) (d : Document) :
    check w = some d ↔ language w ∧ d = parse (String.mk (source w)) := by
  change (if w = annotate (source w) then some (parse (String.mk (source w))) else none) =
    some d ↔ _
  split
  · rename_i e
    exact ⟨fun h => ⟨⟨_,e⟩,(Option.some.inj h).symm⟩,fun h => congrArg some h.2.symm⟩
  · rename_i e
    constructor
    · intro h; contradiction
    · rintro ⟨⟨xs,rfl⟩,_⟩
      exact False.elim (e (by rw [source_annotate]))

theorem check_annotate (s : String) :
    check (annotate s.toList) = some (parse s) :=
  (check_iff ..).mpr ⟨⟨s.toList,rfl⟩, by rw [source_annotate]; rfl⟩

theorem roundtrip (s : String) :
    (check (annotate s.toList)).map interpret = some (CM.parse s) := by
  rw [check_annotate]
  exact congrArg some (interpret_parse s)

end CM.Surface
