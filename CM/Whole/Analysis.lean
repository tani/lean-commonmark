import CM.Whole.Emphasis
import CM.Whole.Priority
import CM.Whole.References
import CM.Whole.Graph
import CM.Whole.Read

/-!
# Relating the three stages on the very same analysis

The trials and delimiter actions here belong to the same final scanner
state. A paragraph cannot borrow a successful control trace from another
input. The reference environment for all paragraphs, including nested
ones, is determined once by the events extracted from the whole document.

This is a relational specification of analysis, not a claim of an indexed
compiler for the whole graph. The path relation checks individual lexical
actions, and the output side still materializes targets.
-/
namespace CM.Whole.Analysis

open InlineGrammar

/-- The first IG selects a path. The second checks its delimiter trace. -/
def InlineJudgment (env : Refs) (src : String) (xs : List Inline) : Prop :=
  ∃ a w t r, Priority.Path {refs := env,rest := src.toList} a w t ∧
    Priority.grammar.Generates w ∧ Emphasis.run t.items = (r,xs) ∧
    Emphasis.checked.Generates r

theorem inline_iff (env : Refs) (src : String) (xs : List Inline) :
    InlineJudgment env src xs ↔ inlines env src = xs := by
  let s : State := {refs := env,rest := src.toList}
  obtain ⟨a,w,⟨path,priority⟩,unique⟩ := Priority.accepted_unique s rfl
  obtain ⟨accepted,output⟩ := Emphasis.checked_inlines env src
  constructor
  · rintro ⟨b,v,t,r,steps,ok,h,_⟩
    rw [(unique _ _ _ steps ok).2.2] at h
    exact output.symm.trans (congrArg Prod.snd h)
  · rintro rfl
    exact ⟨a,w,_,_,path,priority,Prod.ext rfl output,accepted⟩

inductive Build (env : Refs) : Block → Tree → Prop where
  | paragraph {src xs} : InlineJudgment env src xs → Build env (.para src) (.para xs)
  | heading {n src xs} : InlineJudgment env src xs → Build env (.heading n src) (.heading n xs)
  | thematic : Build env .thematic .thematic
  | code {i s} : Build env (.code i s) (.code i s)
  | raw {s} : Build env (.raw s) (.raw s)
  | quote {bs ts} : Each (Build env) bs ts → Build env (.quote bs) (.quote ts)
  | list {n tight bs ts} : Each (Each (Build env)) bs ts →
      Build env (.list n tight bs) (.list n tight ts)

theorem build_iff (env : Refs) (b : Block) (t : Tree) :
    Build env b t ↔ resolveBlock (inlines env) b = t := by
  induction b using resolveBlock.induct generalizing t with
  | case1 s =>
    rw [resolveBlock]
    constructor
    · intro h; cases h with | paragraph e => rw [(inline_iff ..).mp e]
    · rintro rfl; exact .paragraph ((inline_iff ..).mpr rfl)
  | case2 n s =>
    rw [resolveBlock]
    constructor
    · intro h; cases h with | heading e => rw [(inline_iff ..).mp e]
    · rintro rfl; exact .heading ((inline_iff ..).mpr rfl)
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
  | case7 n tight bs ih =>
    rw [resolveBlock]
    have inner := fun xs h => each_iff (ih xs h)
    constructor
    · intro h; cases h with | list e => rw [(each_iff inner _).mp e]
    · rintro rfl; exact .list ((each_iff inner _).mpr rfl)

def Derives (s : String) (d : Document) : Prop :=
  ∃ bs tape, References.extract (normalize s) = (bs,tape) ∧
    Each (Build (References.collect {} tape)) bs d

theorem derives_iff (s : String) (d : Document) :
    Derives s d ↔ Parses s d := by
  rw [parses_iff,parse,References.blocks_eq]
  unfold Derives
  cases References.extract (normalize s) with
  | mk bs tape =>
    simp only [Prod.mk.injEq]
    have eq := each_iff (R := Build (References.collect {} tape)) (xs := bs)
      (fun b _ t => build_iff _ b t) d
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,e⟩; exact eq.mp e
    · intro e; exact ⟨_,_,⟨rfl,rfl⟩,eq.mpr e⟩

/-- Exact statement for every word, including malformed tapes. -/
theorem graph_iff (v : Word) :
    language v ↔ ∃ xs d, decode v = some (xs,d) ∧ Derives (String.mk xs) d := by
  rw [language_iff]
  simp only [decode_iff,derives_iff,and_comm]

/-- A finite decidable test for *membership* in this graph. It does not
decide existence of a grammar for an arbitrary language. -/
def check (v : Word) : Bool :=
  let xs := v.filterMap sourceLetter
  decide (v = encode xs (CM.parse (String.mk xs)))

theorem check_iff (v : Word) : check v = true ↔ language v := by
  rw [check,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨xs,rfl⟩; rw [project]

end CM.Whole.Analysis
