import CM.Whole.Lower
import CM.Ext.Language
import CM.Ext.Refs

/-!
# Necessary conditions on an indexed document graph

Any regular observation of the syntax followed by projection to the input
must give an indexed language. The construction uses the transition
monoid of a left-to-right observer to satisfy the right-to-left guard API.
It supplies both an elimination principle for upper bounds and its
contrapositive for proving impossibility.
-/
namespace CM.Whole.Lower

variable {T Q : Type}
namespace Observer
variable (o : Observer T Q)

/-- Each suffix acts on the finite observer state space. -/
noncomputable def actions : IG.Look.DFA (Q → Q) T := by
  classical
  exact ⟨ExtRefs.functions o.states o.start o.states,
    ExtRefs.functions_all o.states o.all o.start o.states o.all,
    fun t f q => f (o.step q t), id⟩

theorem action_eq (w : List T) (q : Q) :
    o.actions.run w q = w.foldl o.step q := by
  induction w generalizing q with
  | nil => rfl
  | cons t w ih => exact ih _

/-- Neither the transition monoid nor any source words are searched. -/
noncomputable def guard : IG.Probe T Bool := by
  classical
  exact ⟨fun w => decide (o.accept (o.run w)),_,o.actions,
    fun f => decide (o.accept (f o.start)),fun w => by dsimp only; rw [action_eq]; rfl⟩

theorem guard_iff (w : List T) : o.guard.run w = true ↔ o.accept (o.run w) := by
  classical
  exact decide_eq_true_iff

private theorem projection (read : T → Option Char) (w : List T) :
    w.flatMap (fun t => (read t).toList) = w.filterMap read := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    cases h : read t <;> simp [h,ih]

theorem indexed (read : T → Option Char) {L : List T → Prop}
    (h : IG.Indexed L) : IG.Indexed (o.slice read L) := by
  obtain ⟨_,_,g,hg⟩ := (h.filter o.guard).emit (fun t => (read t).toList)
  refine ⟨_,_,g,fun xs => ?_⟩
  rw [hg]
  simp only [slice,projection,guard_iff,and_assoc]

end Observer

variable (encode : Chars → Document → List T) (o : Observer T Q) (read : T → Option Char)

/-- The condition on the syntax test is required only for valid encodings. -/
theorem graph_slice (test : Chars → Document → Prop)
    (source : ∀ xs d, (encode xs d).filterMap read = xs)
    (query : ∀ xs d, o.accept (o.run (encode xs d)) ↔ test xs d) (xs : Chars) :
    o.slice read (Graph encode) xs ↔ test xs (CM.parse (String.mk xs)) := by
  constructor
  · rintro ⟨_,⟨ys,rfl⟩,ok,e⟩
    rw [source] at e
    subst ys
    exact (query _ _).mp ok
  · intro ok
    exact ⟨_,⟨_,rfl⟩,(query _ _).mpr ok,source _ _⟩

theorem indexed_query (test : Chars → Document → Prop)
    (source : ∀ xs d, (encode xs d).filterMap read = xs)
    (query : ∀ xs d, o.accept (o.run (encode xs d)) ↔ test xs d)
    (h : IG.Indexed (Graph encode)) :
    IG.Indexed (fun xs => test xs (CM.parse (String.mk xs))) := by
  obtain ⟨_,_,g,hg⟩ := o.indexed read h
  exact ⟨_,_,g,fun xs => (hg xs).trans (graph_slice encode o read test source query xs)⟩

theorem graph_not_indexed (test : Chars → Document → Prop)
    (source : ∀ xs d, (encode xs d).filterMap read = xs)
    (query : ∀ xs d, o.accept (o.run (encode xs d)) ↔ test xs d)
    (obstruction : ¬ IG.Indexed (fun xs => test xs (CM.parse (String.mk xs)))) :
    ¬ IG.Indexed (Graph encode) :=
  fun h => obstruction (indexed_query encode o read test source query h)

end CM.Whole.Lower
