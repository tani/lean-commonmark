import CM.Surface.MachineBlock
import CM.Surface.MachineScan
import CM.Surface.LoopFilter
import CM.Surface.Rare
import CM.Surface.ProgramIG
import CM.Surface.SmithBound
import CM.Whole.Slice

/-!
# A syntax-only obstruction to indexedness

No reference, image, or URL copying is needed. A regular expression
over the seven lexical chunks selects a single paragraph. Requiring
all singleton delimiters to pair and all possible link tests to fail
implements the product of a two-letter stack and a saturating counter.
The pop of the first stack symbol is rare but frequent in a regular
restriction of the product language.
-/
namespace CM.Surface.Machine
open IG Whole.Lower

theorem runs_not_indexed : ¬ Indexed runs := by
  intro h
  obtain ⟨k,hk⟩ := Smith.indexed_bounded mark h rare
  obtain ⟨w,hw,big⟩ := frequent k
  exact Nat.not_lt.mpr (hk w hw) big

theorem valid_not_indexed : ¬ Indexed Valid :=
  fun h => runs_not_indexed (indexed_loops h)

/-- Only the behavior of L on our one-paragraph encoding matters. -/
theorem source_not_indexed {L : Chars → Prop}
    (test : ∀ w, L (program w) ↔ Valid w) : ¬ Indexed L := by
  intro h
  have e : (fun w => L (program w)) = Valid := funext fun w => propext (test w)
  exact valid_not_indexed (e ▸ indexed_program h : Indexed Valid)

def plain (d : CM.Document) : Bool :=
  match d with
  | [.para xs] => safeList xs
  | _ => false

theorem plain_iff (w : List Op) :
    plain (CM.parse (String.mk (program w))) = true ↔ Valid w := by
  rw [parse_program]
  exact safe_iff w

/-- A non-indexed inverse image stated entirely in terms of the
existing CommonMark semantics, independent of any serialization. -/
theorem plain_not_indexed :
    ¬ Indexed (fun xs => plain (CM.parse (String.mk xs)) = true) :=
  source_not_indexed plain_iff

theorem annotation_not_indexed {T Q : Type} (L : List T → Prop)
    (read : T → Option Char) (o : Observer T Q)
    (test : ∀ w, o.slice read L (program w) ↔ Valid w) :
    ¬ Indexed L :=
  fun h => source_not_indexed test (o.indexed read h)

end CM.Surface.Machine
