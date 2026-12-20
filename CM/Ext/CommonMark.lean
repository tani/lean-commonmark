import CM.Extensions
import CM.Ext.Body
import CM.Ext.Boundary
import CM.Ext.Dash
import CM.Ext.DelimValid
import CM.Ext.Indent
import CM.Ext.Reference
import CM.Ext.RefsLook
import CM.Ext.Tokens
import CM.PageProof
import CM.SpanProof

/-!
# Instantiation at CommonMark rules

The two indexed skeletons retain their small terminal alphabets. Markers
are local to a relation and disappear when projecting back to characters.
-/
namespace CM

namespace IG.LexArm

def choice : List LexArm → PEG
  | [] => .neg .eps
  | a :: ps => .alt a.expr (choice ps)

theorem capture_eq (ps : List LexArm) (xs : Chars) :
    (choice ps).capture xs = derive (rules ps) xs := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    cases h : a.expr.run xs with
    | none => simpa [choice,PEG.capture,PEG.run,h,derive,rules,rule] using ih
    | some z =>
      obtain ⟨n,ys⟩ := z
      simp [choice,PEG.capture,PEG.run,h,derive,rules,rule]

end IG.LexArm

namespace Lex

theorem completeTag_eq (s : String) :
    completeTag s = ((PEG.seq (.alt openTag closeTag) .eof).run s.toList).isSome := rfl

theorem html_projections (xs : Chars) :
    (IG.LexArm.select htmlAlternatives xs).map Prod.fst = htmlWinner.run xs ∧
    (IG.LexArm.select htmlAlternatives xs).map Prod.snd = rawHtml xs :=
  IG.LexArm.projections _ _

def htmlExpr := IG.LexArm.choice htmlAlternatives

/-- For a source program marking admissible cuts, check the exact HTML
capture against that cut, then erase it. No new delimiter is required in
actual source text. -/
def htmlAt (p : IG.Program (Option Char)) : IG.Program Char :=
  (p.filter (PEG.Boundary.probe htmlExpr)).emit Option.toList

theorem rawHtml_iff (u z : Chars) :
    rawHtml (u ++ z) = some (String.mk u,z) ↔
      htmlExpr.run (u ++ z) = some (u.length,z) := by
  change derive (IG.LexArm.rules htmlAlternatives) _ = _ ↔ _
  rw [← IG.LexArm.capture_eq]
  change htmlExpr.capture _ = _ ↔ _
  unfold PEG.capture
  cases h : htmlExpr.run (u ++ z) with
  | none => simp
  | some pair =>
    obtain ⟨n,ys⟩ := pair
    have len := (PEG.run_sound htmlExpr h).1
    rw [List.length_append] at len
    constructor
    · intro hit
      have e : ys = z := (Prod.mk.inj (Option.some.inj hit)).2
      rw [e] at len
      rw [e,show n = u.length by omega]
    · intro hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      simp

theorem htmlAt_iff (p : IG.Program (Option Char)) (xs : Chars) :
    (htmlAt p).denotes xs ↔ ∃ u z, xs = u ++ z ∧ p.denotes (PEG.Boundary.mark u z) ∧
      rawHtml xs = some (String.mk u,z) := by
  simp only [htmlAt,IG.Program.denotes,PEG.Boundary.probe,PEG.Boundary.check_iff]
  constructor
  · rintro ⟨_,⟨hl,u,z,rfl,hp⟩,rfl⟩
    rw [PEG.Boundary.erase]
    exact ⟨u,z,rfl,hl,(rawHtml_iff u z).mpr hp⟩
  · rintro ⟨u,z,rfl,hl,hp⟩
    exact ⟨PEG.Boundary.mark u z,⟨hl,u,z,rfl,(rawHtml_iff u z).mp hp⟩,PEG.Boundary.erase u z⟩

theorem htmlAt_indexed (p : IG.Program (Option Char)) :
    IG.Indexed (fun xs => ∃ u z, xs = u ++ z ∧ p.denotes (PEG.Boundary.mark u z) ∧
      rawHtml xs = some (String.mk u,z)) :=
  (IG.Program.expressivity _).mp ⟨htmlAt p,htmlAt_iff p⟩

end Lex

namespace ExtRefs.Labels

def probe : IG.Probe Char Answer :=
  ⟨peek,Window,machine,fun z => answer z.val,fun xs => by dsimp only; rw [run]; rfl⟩

def afterGap := IG.Probe.after Lex.gap probe

theorem afterGap_eq (xs : Chars) :
    afterGap.run xs = (Lex.gap.run xs).map (fun r => answer r.2) := by
  simp only [afterGap, IG.Probe.after, PEG.Finite.suffix,probe,peek,answer_take]

end ExtRefs.Labels

namespace IG.Program
variable {A T : Type} [DecidableEq A]

/-- Reference policies are an application of a generic regular filter. -/
def refs (p : Program T) (policy : ExtRefs.Policy A T) : Program T :=
  p.filter ⟨policy.check,_,policy.machine,policy.accept,fun _ => rfl⟩

theorem refs_iff (p : Program T) (policy : ExtRefs.Policy A T) (w : List T) :
    (p.refs policy).denotes w ↔ p.denotes w ∧ policy.Valid w :=
  and_congr_right fun _ => policy.check_iff w

theorem refs_indexed (p : Program T) (policy : ExtRefs.Policy A T) :
    Indexed (fun w => p.denotes w ∧ policy.Valid w) :=
  (expressivity _).mp ⟨p.refs policy,p.refs_iff policy⟩

end IG.Program

namespace IG.Examples

noncomputable def scalars : PEG.Finite.Domain Char := ⟨Classes.chars,Classes.mem_chars⟩
noncomputable def blocks : Program Char := (.base PageIG.grammar : Program _).preimage scalars PageIG.tok
noncomputable def spans : Program Char := (.base SpanIG.grammar : Program _).preimage scalars SpanIG.tokenize

theorem block_embedding (s : String) (d : Document) (h : PageIG.parse s = some d) :
    blocks.denotes (Classes.literalTape (PageIG.source s)) := by
  simp only [blocks,Program.denotes,Classes.map_tape]
  exact PageIG.parse_sound h

theorem span_embedding {refs : Refs} {s : String} {xs : List Inline} {n : Nat}
    (h : SpanIG.parse refs s = some (xs,n)) : spans.denotes s.toList :=
  (SpanIG.parse_sound h).1

/- Width priority uses complementary positive branches on their specified
domains. No general complement operator on indexed languages is required. -/
open PageIG in
theorem fence_complement (c : PageIG.Tok) (hc : c = .wave ∨ c = .back)
    (n m : Nat) (path : List PageIG.Flag) :
    (¬ grammar.Derives (.short c) (widthStack n path) (List.replicate m c)) ↔
      grammar.Derives (.long c) (widthStack n path) (List.replicate m c) := by
  rw [short_iff c hc,long_iff c hc,Nat.not_lt]

open SpanIG in
theorem tick_complement (n m : Nat) (pos : 0 < m) :
    (¬ grammar.Derives .equal (widthStack n) (List.replicate m .tick)) ↔
      (grammar.Derives .shortStart (widthStack n) (List.replicate m .tick) ∨
       grammar.Derives .longer (widthStack n) (List.replicate m .tick)) := by
  rw [equal_iff,interior_iff n m pos]
  constructor
  · exact fun h e => h (by rw [e])
  · intro h e; exact h (by simpa using congrArg List.length e)

end IG.Examples
end CM
