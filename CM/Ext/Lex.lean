import CM.Ext.Probe

/-!
# Named lexical alternatives

The selected alternative is observable by the grammar. Its capture and
residual input are available to the renderer without extending the domain
of the finite observation. Both projections use the same committed match.
-/
namespace CM.IG

structure LexArm where
  name : String
  expr : PEG

namespace LexArm

def rules (ps : List LexArm) : List (CM.Rule Chars (String × Chars)) :=
  ps.map fun a => rule a.name a.expr.capture

def winner (ps : List LexArm) : Probe Char (Option String) :=
  Probe.first (ps.map fun a => (a.name, Probe.peg a.expr))

def select (ps : List LexArm) (xs : Chars) : Option (String × String × Chars) :=
  ps.findSome? fun a => (a.expr.capture xs).map (a.name,·)

theorem projections (ps : List LexArm) (xs : Chars) :
    (select ps xs).map Prod.fst = (winner ps).run xs ∧
    (select ps xs).map Prod.snd = derive (rules ps) xs := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ps ih =>
    cases h : a.expr.run xs with
    | none =>
      simpa [select, winner, Probe.first, Probe.peg, rules, derive, rule, PEG.capture,h] using ih
    | some pair =>
      rcases pair with ⟨n,ys⟩
      simp [select, winner, Probe.first, Probe.peg, rules, derive, rule, PEG.capture,h]
end LexArm
end CM.IG
