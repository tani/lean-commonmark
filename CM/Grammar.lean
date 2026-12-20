import CM.Parser
import CM.BlockProof
import CM.InlineProof
import CM.Judgment

/-!
# CommonMark as a syntax-directed, ordered attribute grammar

The nonterminal `Elaborates Γ b t` has inherited attributes Γ (all definitions)
and b (physical block structure) and synthesizes a resolved tree t. Its two
recursive productions pass Γ unchanged to every child, including children
preceding the definition text. `Each` is the sequence nonterminal from
CM.Judgment. Neither references nor inline syntax are interpreted in code.
-/
namespace CM

inductive Elaborates (Γ : Refs) : Block → Tree → Prop
  | paragraph {s xs} : InlineGrammar.Generates Γ s xs →
      Elaborates Γ (.para s) (.para xs)
  | heading {n s xs} : InlineGrammar.Generates Γ s xs →
      Elaborates Γ (.heading n s) (.heading n xs)
  | thematic : Elaborates Γ .thematic .thematic
  | code {i s} : Elaborates Γ (.code i s) (.code i s)
  | raw {s} : Elaborates Γ (.raw s) (.raw s)
  | quote {bs ts} : Each (Elaborates Γ) bs ts →
      Elaborates Γ (.quote bs) (.quote ts)
  | list {n tight bs ts} : Each (Each (Elaborates Γ)) bs ts →
      Elaborates Γ (.list n tight bs) (.list n tight ts)

/-- The start production. The synthesized environment of the entire first
subderivation becomes the inherited environment of the second. -/
inductive Parses (source : String) : Document → Prop
  | document {bs Γ ts} :
      BlockGrammar.Blocks (normalize source) bs Γ →
      Each (Elaborates Γ) bs ts →
      Parses source ts

theorem elaborates_iff (Γ : Refs) (b : Block) (t : Tree) :
    Elaborates Γ b t ↔ resolveBlock (inlines Γ) b = t := by
  induction b using resolveBlock.induct generalizing t with
  | case1 s =>
    rw [resolveBlock]
    constructor
    · intro h; cases h with | paragraph e => rw [InlineGrammar.inlines_iff.mpr e]
    · rintro rfl; exact .paragraph (InlineGrammar.inlines_iff.mp rfl)
  | case2 n s =>
    rw [resolveBlock]
    constructor
    · intro h; cases h with | heading e => rw [InlineGrammar.inlines_iff.mpr e]
    · rintro rfl; exact .heading (InlineGrammar.inlines_iff.mp rfl)
  | case3 =>
    rw [resolveBlock]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .thematic
  | case4 i s =>
    rw [resolveBlock]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .code
  | case5 s =>
    rw [resolveBlock]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .raw
  | case6 bs ih =>
    rw [resolveBlock]
    constructor
    · intro h; cases h with | quote e => rw [(each_iff ih _).mp e]
    · rintro rfl; exact .quote ((each_iff ih _).mpr rfl)
  | case7 n tight items ih =>
    rw [resolveBlock]
    have inner := fun bs h => each_iff (ih bs h)
    constructor
    · intro h; cases h with | list e => rw [(each_iff inner _).mp e]
    · rintro rfl; exact .list ((each_iff inner _).mpr rfl)

theorem forest_iff (Γ : Refs) (bs : List Block) (ts : Document) :
    Each (Elaborates Γ) bs ts ↔ bs.map (resolveBlock (inlines Γ)) = ts :=
  each_iff (fun b _ => elaborates_iff Γ b) ts

/-- Soundness and completeness of the executable interpretation with respect
to the inference system. This is an internal theorem, independent of the
external test suite and of any prose-spec equivalence claim. -/
theorem parses_iff (s : String) (ts : Document) : Parses s ts ↔ parse s = ts := by
  constructor
  · rintro ⟨h, e⟩
    unfold parse
    rw [BlockGrammar.blocks_iff.mp h]
    exact (forest_iff _ _ _).mp e
  · rintro rfl
    unfold parse
    cases h : blocks (normalize s) with
    | mk bs Γ =>
      exact .document (BlockGrammar.blocks_iff.mpr h) ((forest_iff Γ bs _).mpr rfl)

theorem unambiguous (s : String) :
    ∃ t, Parses s t ∧ ∀ u, Parses s u → u = t :=
  ⟨parse s, (parses_iff s _).mpr rfl, fun u h => ((parses_iff s u).mp h).symm⟩

theorem render_iff (s h : String) :
    (∃ t, Parses s t ∧ Html.render t = h) ↔ toHtml s = h := by
  simp [parses_iff, toHtml]

end CM
