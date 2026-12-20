import CM.Notation
import CM.NestedIG
import CM.MultiIG

/-! Two independently readable definitions. Definitional equality transfers
all theorems and executable certificates to these surface grammars. -/
namespace CM.NestedIG

def literal : IG.Grammar Sym Flag Char := indexed% .start {
  .start ↗ .base ⇒ .head,
  .head ⇒ [T('+'), T(' '), N(.grow)],
  .grow ↗ .mark ⇒ .head,
  .head ⇒ [T('~'), T('~'), T('~'), T('\n'), N(.rows)],
  .rows ⇒ [N(.pad), T('x'), T('\n'), N(.rows)],
  .rows ⇒ [N(.pad), T('y'), T('\n')],
  .pad ↘ .mark ⇒ [T(' '), T(' '), N(.pad)],
  .pad ↘ .base ⇒ []
}

theorem literal_eq : literal = grammar := rfl

end CM.NestedIG
namespace CM.MultiIG

def literal : G := indexed% .start {
  .start ⇒ [T('~'), T('~'), T('~'), N(.seed)],
  .seed ↗ () ⇒ .inc,
  .inc ↗ () ⇒ .head,
  .head ⇒ [T('~'), N(.inc)],
  .head ⇒ [T('\n'), N(.rows)],
  .rows ⇒ [N(.cell), T('\n'), N(.rows)],
  .rows ⇒ [T('x'), T('\n')],
  .cell ↘ () ⇒ [T('~'), N(.cell)],
  .cell ⇒ []
}

theorem literal_eq : literal = raw := rfl

end CM.MultiIG
