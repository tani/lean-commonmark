import CM.Ext.Language
import CM.Ext.Attr
import CM.Ext.Stack
import CM.Ext.Combined

/-!
# Conservative indexed-grammar extensions

Production-local operators take a named finite grammar. Global operators
compose on arbitrary programs. The semantics below uses source judgments
only. In particular, it never defines membership as success of a compiler,
a certificate search procedure or a CommonMark test.
-/
namespace CM.IG

section
variable {T A N F Q : Type}

/-- A stack state can choose a different suffix observer on every rule. -/
theorem Combined.indexed (g : Grammar N F T) (m : Look.DFA Q F)
    (tests : Rule N F T → Q → Probe T Bool) :
    Indexed (Combined.Generates g m fun r q => (tests r q).run) := by
  obtain ⟨N',F',g',h⟩ :=
    Guard.indexed (StackTest.compile g m (fun _ _ => true)) (Combined.liftTests tests)
  exact ⟨N',F',g',fun w =>
    (h w).trans (Combined.compile_iff g m (fun r q => (tests r q).run) w)⟩

end

/-- Local tests consume an *observation*, never an arbitrary derivation
oracle. Terminal changes are explicit in the type. -/
inductive Program : Type → Type 1 where
  | base (g : Grammar N F T) : Program T
  | rewrite (g : StackExt.Grammar N F T) : Program T
  | attributes (g : Grammar N F T) (D : Attr.Signature N)
      (ok : Rule D.Node F T → Bool)
      (accept : D.Inh g.start × D.Syn g.start → Bool) : Program T
  | inspect (g : Grammar N F T) (m : Look.DFA Q F)
      (ok : Rule N F T → Q → Bool) : Program T
  | guarded (g : Grammar N F T) (tests : Rule N F T → Probe T Bool) : Program T
  | joint (g : Grammar N F T) (m : Look.DFA Q F)
      (tests : Rule N F T → Q → Probe T Bool) : Program T
  | filter (p : Program T) (test : Probe T Bool) : Program T
  | preimage (p : Program T) (alphabet : PEG.Finite.Domain A) (token : A → T) : Program A
  | emit (p : Program T) (out : T → List A) : Program A

namespace Program
variable {T A : Type}

def denotes {T : Type} : Program T → Lang T
  | .base g => g.Generates
  | .rewrite g => g.Generates
  | .attributes g d ok accept => Attr.Generates g d ok accept
  | .inspect g m ok => StackTest.Generates g m ok
  | .guarded g tests => Guard.Generates g fun r => (tests r).run
  | .joint g m tests => Combined.Generates g m fun r q => (tests r q).run
  | .filter p test => fun w => p.denotes w ∧ test.run w = true
  | .preimage p _ token => fun w => p.denotes (w.map token)
  | .emit p out => fun w => ∃ u, p.denotes u ∧ u.flatMap out = w

/-- Elimination is uniform in the input word. The compiler may be too
large to run. Its existence suffices for the expressivity argument. -/
theorem conservative (p : Program T) : Indexed p.denotes := by
  induction p with
  | base g => exact Indexed.base g
  | rewrite g => exact ⟨_,_,g.compile,g.compile_iff⟩
  | attributes g d ok accept => exact ⟨_,_,Attr.compile g d ok accept,Attr.compile_iff g d ok accept⟩
  | inspect g m ok => exact ⟨_,_,StackTest.compile g m ok,StackTest.compile_iff g m ok⟩
  | guarded g tests => exact Guard.indexed g tests
  | joint g m tests => exact Combined.indexed g m tests
  | filter _ test ih => exact ih.filter test
  | preimage _ d token ih => exact ih.preimage d token
  | emit _ out ih => exact ih.emit out

/-- Equality of the two language classes. The reverse direction is the
unchanged embedding of the original production syntax. -/
theorem expressivity (L : Lang T) :
    (∃ p : Program T, ∀ w, p.denotes w ↔ L w) ↔ Indexed L := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨N,F,g,hg⟩ := p.conservative
    exact ⟨N,F,g,fun w => (hg w).trans (h w)⟩
  · rintro ⟨_,_,g,h⟩
    exact ⟨.base g,h⟩

/-- This is the only general output action. It may inspect its input but
acceptance cannot depend on the result. -/
def renders (p : Program T) (render : List T → A) (w : List T) (y : A) : Prop :=
  p.denotes w ∧ render w = y

theorem output_erasure (p : Program T) (render : List T → A) (w : List T) :
    (∃ y, p.renders render w y) ↔ p.denotes w :=
  ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

end Program
end CM.IG
