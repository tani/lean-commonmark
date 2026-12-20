import CM.Grammar
import CM.Destination

/-!
# Typed composition of attribute productions

A nonterminal is indexed by its inherited and synthesized attribute sorts.
Composition introduces an existential intermediate attribute. Repetition
over a forest preserves the order of the children. A semantic action can
select the next nonterminal using the attributes synthesized so far.
Each constructor supplies a verified executable interpretation.
-/
namespace CM

structure NT (I O : Type) where
  denotes : I → O → Prop
  run : I → O
  correct : ∀ i o, denotes i o ↔ run i = o

namespace NT
variable {I J K : Type}

def action (f : I → J) : NT I J :=
  ⟨fun i j => f i = j, f, fun _ _ => Iff.rfl⟩

def seq (p : NT I J) (q : NT J K) : NT I K where
  denotes i k := ∃ j, p.denotes i j ∧ q.denotes j k
  run i := q.run (p.run i)
  correct i k := by simp [p.correct, q.correct]

def children (p : NT I J) : NT (List I) (List J) where
  denotes := Each p.denotes
  run xs := xs.map p.run
  correct _ _ := each_iff (fun i _ => p.correct i) _

def withEnv (p : I → NT J K) : NT (J × I) K where
  denotes x y := (p x.2).denotes x.1 y
  run x := (p x.2).run x.1
  correct x y := (p x.2).correct x.1 y

def ordered (rs : List (Rule I J)) : NT I (Option J) where
  denotes x y := match y with
    | some v => First rs x v
    | none => ¬ ∃ v, First rs x v
  run := derive rs
  correct x y := by
    cases y with
    | some v => exact first_iff
    | none =>
      simp only [first_iff]
      cases derive rs x <;> simp

def lexical (p : PEG) : NT Chars PEG.Result :=
  ⟨PEG.Judges p, p.run, fun _ _ => PEG.judges_iff⟩

scoped infixr:55 " ⟶ₐ " => CM.NT.seq

end NT

namespace Language
open NT

def physical : NT String (List Block × Refs) :=
  ⟨fun s z => BlockGrammar.Blocks s z.1 z.2, blocks, by
    rintro s ⟨bs, Γ⟩; exact BlockGrammar.blocks_iff⟩

def span (Γ : Refs) : NT String (List Inline) :=
  ⟨InlineGrammar.Generates Γ, inlines Γ, fun _ _ => InlineGrammar.inlines_iff.symm⟩

def block (Γ : Refs) : NT Block Tree :=
  ⟨Elaborates Γ, resolveBlock (span Γ).run, elaborates_iff Γ⟩

/-- Document → NormalizedSource PhysicalForest ResolvedForest -/
def document : NT String Document :=
  action normalize ⟶ₐ physical ⟶ₐ withEnv (fun Γ => children (block Γ))

def html := document ⟶ₐ action Html.render

theorem language_iff (s : String) (ts : Document) :
    document.denotes s ts ↔ Parses s ts := by
  rw [document.correct, parses_iff]
  rfl

theorem html_eq (s : String) : html.run s = toHtml s := rfl

end Language
end CM

/-- Proof erasure yields the same program as `Language.document.run`. -/
def CM.certified (s : String) : { t : CM.Document // CM.Parses s t } :=
  ⟨CM.Language.document.run s,
    (CM.Language.language_iff s _).mp ((CM.Language.document.correct s _).mpr rfl)⟩
