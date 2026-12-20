import CM.Whole.Restrict
import CM.Whole.Triplicate
import CM.Extensions

/-!
# Why full reference expansion prevents the proposed indexed upper bound

Theorem `projection_eq` identifies a regular restriction followed by
a letter homomorphism with the triple copy of the one-bracket Dyck
language. There are no external hypotheses in this equality or in
`indexed_implies_triple`. The last corollaries explicitly take the
known non-indexedness of that language as an argument. See Ibarra and
McQuillan, arXiv:2405.08988, Example 7. No Lean axiom for the external
result is introduced here.
-/
namespace CM.Whole
open IG

theorem erase_source (xs : Chars) : (xs.map Sum.inl).flatMap output = [] := by
  induction xs <;> simp_all [output]

theorem output_doc (xs w : Chars) (hw : Parens w) :
    (encode xs (Triplicate.doc w)).flatMap output = triple w := by
  simp only [encode,List.flatMap_append,erase_source,List.nil_append,Triplicate.doc,
    blocks,block,spans,leaf,List.map_cons,List.map_append,List.flatMap_cons,output,
    List.flatMap_append,output_target w hw,List.map_nil,List.flatMap_nil,List.append_nil]
  simp [string,output,keep,paren,triple,
    show "x".toList = ['x'] by rfl,show " ".toList = [' '] by rfl]

/-- The visible structure and projection assumptions suffice only on
serializations of real parser outputs. No external validator is used. -/
structure Exposure {T : Type} (e : Chars → Document → List T) where
  src : T → Option Char
  test : Probe T Bool
  emit : T → Chars
  recover : ∀ xs d, (e xs d).filterMap src = xs
  single : ∀ xs d, test.run (e xs d) = true ↔ ∃ content, d = [.para content]
  read : ∀ w, Parens w → (e (candidate w) (Triplicate.doc w)).flatMap emit = triple w

namespace Exposure
variable {T : Type} {e : Chars → Document → List T} (a : Exposure e)

def filter : Probe T Bool := (template.pull a.src).conj a.test

theorem filter_iff (xs : Chars) :
    a.filter.run (e xs (CM.parse (String.mk xs))) = true ↔
      ∃ w, DyckTree w ∧ xs = candidate w := by
  change (template.run ((e xs _).filterMap a.src) && a.test.run (e xs _)) = true ↔ _
  rw [Bool.and_eq_true,a.recover,template_iff,a.single]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,ok⟩
    exact ⟨w,((Triplicate.parse_iff w hw).mp ok).tree,rfl⟩
  · rintro ⟨w,h,rfl⟩
    exact ⟨⟨w,h.parens,rfl⟩,(Triplicate.parse_iff w h.parens).mpr h.dyck⟩

theorem extraction (v : Chars) :
    (∃ t, (Lower.Graph e t ∧ a.filter.run t = true) ∧ t.flatMap a.emit = v) ↔
      copies v := by
  constructor
  · rintro ⟨_,⟨⟨xs,rfl⟩,ok⟩,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (a.filter_iff xs).mp ok
    refine ⟨w,hw,?_⟩
    change (e _ (CM.parse (Triplicate.source w))).flatMap _ = _
    rw [Triplicate.parse_yes w hw.parens hw.dyck,a.read w hw.parens]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨_,⟨⟨candidate w,rfl⟩,(a.filter_iff _).mpr ⟨w,hw,rfl⟩⟩,?_⟩
    change (e _ (CM.parse (Triplicate.source w))).flatMap _ = _
    rw [Triplicate.parse_yes w hw.parens hw.dyck,a.read w hw.parens]

include a in
theorem indexed_implies_triple (h : Indexed (Lower.Graph e)) : Indexed copies := by
  obtain ⟨N,F,g,hg⟩ := (h.filter a.filter).emit a.emit
  exact ⟨N,F,g,fun w => (hg w).trans (a.extraction w)⟩

end Exposure

def visible : Exposure encode :=
  ⟨sourceLetter,oneParagraph,output,project,paragraph_iff,fun w hw => output_doc _ w hw⟩

theorem projection_eq : projection language = copies :=
  funext fun v => propext (visible.extraction v)

theorem indexed_implies_triple : Indexed language → Indexed copies :=
  visible.indexed_implies_triple

/-- The one remaining premise is the external triple-copy theorem
specialized to the one-sided, one-bracket Dyck language. -/
theorem not_indexed_of_triple (external : ¬ Indexed copies) : ¬ Indexed language :=
  fun h => external (indexed_implies_triple h)

theorem no_program_of_triple (external : ¬ Indexed copies) :
    ¬ ∃ p : Program Sym, ∀ w, p.denotes w ↔ language w :=
  fun h => not_indexed_of_triple external ((Program.expressivity language).mp h)

theorem separation_of_triple (external : ¬ Indexed copies) :
    ¬ Indexed language ∧ ¬ Lower.MCFL language ∧ ¬ Lower.Conventional language :=
  ⟨not_indexed_of_triple external,not_mcfl,not_conventional⟩

end CM.Whole
