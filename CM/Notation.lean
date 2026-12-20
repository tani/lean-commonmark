import CM.Indexed

/-!
# Notation for finite indexed grammars

A right-hand side alternates terminals (T) and nonterminals (N).
Only the three Aho rule constructors can be built here. The syntax
expands to plain data, and is independent of the certificate checker.
-/
namespace CM.IG

declare_syntax_cat igsym
syntax "N(" term ")" : igsym
syntax "T(" term ")" : igsym
syntax "igSymbol% " igsym : term
macro_rules
  | `(igSymbol% N($x)) => `(Sum.inl $x)
  | `(igSymbol% T($x)) => `(Sum.inr $x)

declare_syntax_cat igclause
syntax term:max " ⇒ " "[" igsym,* "]" : igclause
syntax term:max " ↗ " term:max " ⇒ " term:max : igclause
syntax term:max " ↘ " term:max " ⇒ " "[" igsym,* "]" : igclause
syntax "igRule% " igclause : term
macro_rules
  | `(igRule% $lhs:term ⇒ [$xs:igsym,*]) =>
    `(CM.IG.Rule.copy $lhs [$[igSymbol% $xs:igsym],*])
  | `(igRule% $lhs:term ↗ $flag:term ⇒ $child:term) =>
    `(CM.IG.Rule.push $lhs $child $flag)
  | `(igRule% $lhs:term ↘ $flag:term ⇒ [$xs:igsym,*]) =>
    `(CM.IG.Rule.pop $lhs $flag [$[igSymbol% $xs:igsym],*])

syntax "indexed% " term:max " {" igclause,* "}" : term
macro_rules
  | `(indexed% $x:term { $rs:igclause,* }) =>
    `(CM.IG.Grammar.mk $x [$[igRule% $rs:igclause],*])

end CM.IG
