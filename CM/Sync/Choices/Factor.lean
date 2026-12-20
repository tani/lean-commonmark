import CM.Sync.Choices.Dependence
import CM.Sync.Choices.Keys
import CM.Sync.Choices.Select

/-!
# Separating choice of the definition tape, tree and roles

On direct words the candidate supplies the presence table used by both
grammar passes. Its values are finite-state observations. The predicate
for the ordered definition tape remains separate, including all shadowed
definitions. No tree equality is inferred from equality of key sets.
-/
namespace CM.Sync.Choices
open IG Whole

def forestChoice (m : Deferred.Presence) (w : Word) : Prop :=
  (direct w).map Surface.Document.trees = some
    ((References.extract (normalize (String.mk (source w)))).1.map (Surface.tree m))

def definitionChoice (w : Word) : Prop :=
  (direct w).map Surface.Document.definitions = some
    (References.extract (normalize (String.mk (source w)))).2

def roleChoice (m : Deferred.Presence) (w : Word) : Prop :=
  tags w = Role.project (source w)
    (Surface.blockSpans (Surface.inlineSpans m) (String.mk (source w)))

def directTree (w : Word) : Prop :=
  direct w = some (Surface.parse (String.mk (source w)))

def replayTree (w : Word) : Prop :=
  ¬ Packed (source w) ∧ (payload w).any Prod.fst = true

end CM.Sync.Choices
