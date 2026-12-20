import CM.Transducer.DSL.Loader
import CM.Surface.Syntax

/-! Executable grammar. Loading and execution do not require the exporter
or an equivalence theorem about another parser. -/
open Lean CM.Transducer.DSL
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  let text := include_str "CommonMark.td"
  Elab.Command.liftCoreM do
    let scope ← load `CM.Transducer.Generated text
    -- Only the signatures are shared with the existing data model.
    for src in [``CM.normalize,``CM.Whole.References.extract,``CM.Surface.presence,``CM.Surface.tree] do
      let target := `CM.Transducer.Generated ++ src
      unless scope.symbols.find? src == some target do throwError "missing production {src}"
      let ci ← getConstInfo src
      addAndCompile (.defnDecl {
        name := `CM.Transducer.Entry ++ src,levelParams := [],type := ci.type,
        value := mkConst target,hints := .abbrev,safety := .safe})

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

def Flow.denote : Flow A B → A → B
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

def execute (s : String) : Surface.Document := grammar.denote s

theorem native_eq (s : String) : execute s = grammar.denote s := by
  rfl

end CM.Transducer
