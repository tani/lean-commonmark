import CM.Transducer.DSL.Loader
import CM.Surface.Syntax

/-! Load a closed grammar, then check the equivalence of the entry point
and the three control rules separately by kernel conversion. The exporter
is not imported by this module. -/
open Lean CM.Transducer.DSL
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  let text := include_str "CommonMark.td"
  Elab.Command.liftCoreM do
    let scope ← load `CM.Transducer.Generated text
    for src in [``CM.normalize,``CM.Whole.References.extract,``CM.Surface.presence,``CM.Surface.tree] do
      let ci ← getConstInfo src
      let exportName := `CM.Transducer.Entry ++ src
      addDecl (.defnDecl {
        name := exportName,levelParams := [],type := ci.type,
        value := mkConst (`CM.Transducer.Generated ++ src),hints := .abbrev,safety := .safe})
      certify (exportName ++ `correct) exportName src
    for (thm,src) in [
        (`CM.Transducer.dispatch_eq,``CM.Whole.References.dispatch),
        (`CM.Transducer.step_eq,``CM.Whole.Deferred.step),
        (`CM.Transducer.resolve_eq,``CM.Surface.Pending.resolve),
        (`CM.Transducer.compiled_eq,``CM.Surface.parse)] do
      let target := `CM.Transducer.Generated ++ src
      unless scope.symbols.find? src == some target do throwError "missing production {src}"
      certify thm target src

namespace CM.Transducer
open Whole

/-- Typed routing for document productions. There is deliberately no
constructor lifting a host function. The four nonterminal calls refer
to definitions assembled from the checked graph. -/
inductive Flow : Type → Type → Type 1 where
  | first : Flow (A × B) A
  | second : Flow (A × B) B
  | seq : Flow A B → Flow B C → Flow A C
  | both : Flow A B → Flow A C → Flow A (B × C)
  | each : Flow (E × A) B → Flow (E × List A) (List B)
  | normalize : Flow String String
  | blocks : Flow String (List Block × References.Tape)
  | keys : Flow References.Tape Deferred.Presence
  | tree : Flow (Deferred.Presence × Block) Surface.Tree
  | document : Flow (References.Tape × List Surface.Tree) Surface.Document

noncomputable def Flow.denote : Flow A B → A → B
  | .first => Prod.fst
  | .second => Prod.snd
  | .seq f g => fun x => g.denote (f.denote x)
  | .both f g => fun x => (f.denote x,g.denote x)
  | .each f => fun (m,xs) => xs.map (fun x => f.denote (m,x))
  | .normalize => Entry.CM.normalize
  | .blocks => Entry.CM.Whole.References.extract
  | .keys => Entry.CM.Surface.presence
  | .tree => fun (m,x) => Entry.CM.Surface.tree m x
  | .document => fun (ds,ts) => ⟨ds,ts⟩

infixr:55 " ⟶ᵀ " => Flow.seq

/-- Share the binding tape. Inline construction receives only presence. -/
def forest : Flow (List Block × References.Tape) (List Surface.Tree) :=
  .both (.second ⟶ᵀ .keys) .first ⟶ᵀ .each .tree

def grammar : Flow String Surface.Document :=
  .normalize ⟶ᵀ .blocks ⟶ᵀ .both .second forest ⟶ᵀ .document

theorem grammar_eq : grammar.denote = Surface.parse := by
  funext s
  simp only [grammar, forest, Flow.denote, Entry.CM.normalize.correct,
    Entry.CM.Whole.References.extract.correct, Entry.CM.Surface.presence.correct,
    Entry.CM.Surface.tree.correct]
  unfold Surface.parse
  cases References.extract (normalize s)
  rfl

theorem grammar_compiled : grammar.denote = Generated.CM.Surface.parse :=
  grammar_eq.trans compiled_eq.symm

/- Compile the four closed entry rules by their individually verified
native implementations. Neither the document program nor its denotation
is rewritten to the existing parser. -/
attribute [csimp] Entry.CM.normalize.correct Entry.CM.Whole.References.extract.correct
  Entry.CM.Surface.presence.correct Entry.CM.Surface.tree.correct

def execute (s : String) : Surface.Document :=
  let (bs,ds) := Entry.CM.Whole.References.extract (Entry.CM.normalize s)
  let m := Entry.CM.Surface.presence ds
  ⟨ds,bs.map (Entry.CM.Surface.tree m)⟩

theorem native_eq (s : String) : execute s = grammar.denote s := by
  simp only [execute, grammar, forest, Flow.denote]

theorem execute_eq (s : String) : execute s = Surface.parse s := by
  rw [native_eq,grammar_eq]

end CM.Transducer
