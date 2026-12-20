import CM.Surface.Obstruction
import CM.Surface.Annotation

/-! Only structural tags, read by a two-state automaton, are used to
select the non-indexed syntax. No comparison of target or text payloads
is made by the observer. -/
namespace CM.Surface
open Whole.Lower

def permitted : Edge → Bool
  | (_, .link) | (_, .reference) | (_, .image) | (_, .refImage) | (_, .stray) => false
  | _ => true

def observer : Observer Letter Bool where
  states := [false,true]
  all := by intro b; cases b <;> simp
  start := true
  step b a := b && ((event a).map permitted).getD true
  accept b := b = true

private theorem observe_aux (w : Word) (b : Bool) :
    w.foldl observer.step b = (b && (events w).all permitted) := by
  induction w generalizing b with
  | nil => simp [events]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases h : event x <;> simp [events,observer,h,Bool.and_assoc]

theorem observe (w : Word) :
    observer.accept (observer.run w) ↔ (events w).all permitted = true := by
  rw [Observer.run,observe_aux]
  rfl

private theorem allowed (k : Kind) (xs : List Edge) :
    (surround k xs).all permitted =
      (permitted (true,k) && xs.all permitted) := by
  cases k <;> simp [surround,permitted]

mutual
  private theorem leaf_ok (r : Refs) (x : Inline) :
      (leaf x).all permitted = Machine.safe (evalInline r x) := by
    cases x with
    | text s =>
      simp only [leaf,allowed,evalInline,Machine.safe,textKind]
      split <;> simp_all [permitted]
      rename_i h
      exact h.resolve_left
    | link d _ | image d _ => cases d <;> simp [leaf,allowed,permitted,evalInline,Machine.safe,destKind]
    | emph xs | strong xs =>
      simp [leaf,allowed,permitted,evalInline,Machine.safe,leaves_ok r xs]
    | code _ | raw _ | softBreak | hardBreak => simp [leaf,allowed,evalInline,permitted,Machine.safe]
  private theorem leaves_ok (r : Refs) (xs : List Inline) :
      (leaves xs).all permitted = Machine.safeList (xs.map (evalInline r)) := by
    cases xs with
    | nil => rfl
    | cons x xs => simp [leaves,Machine.safeList,leaf_ok r x,leaves_ok r xs]
end

private theorem para_ok (d : Document) (xs : List CM.Inline)
    (e : interpret d = [.para xs]) :
    (outline d.trees).all permitted = Machine.safeList xs := by
  unfold interpret at e
  cases h : d.trees with
  | nil => simp [h] at e
  | cons t ts =>
    rw [h,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at e
    obtain ⟨ht,rfl⟩ := e
    cases t <;> simp [evalTree] at ht
    subst xs
    simp [outline,branch,allowed,permitted]
    exact leaves_ok _ _

variable {render : Chars → Word}

/-- Projection after a regular constraint on the syntax alone. -/
theorem Faithful.machine (h : Faithful render) (w : List Machine.Op) :
    observer.slice Sum.getLeft? (graph render) (Machine.program w) ↔ Machine.Valid w := by
  have obs : observer.accept (observer.run (render (Machine.program w))) ↔ Machine.Valid w := by
    rw [observe,h.tree,para_ok _ _ ((interpret_parse _).trans (Machine.parse_program w))]
    exact Machine.safe_iff w
  constructor
  · rintro ⟨_,⟨xs,rfl⟩,ok,e⟩
    have eq := (h.raw xs).symm.trans e
    subst xs
    exact obs.mp ok
  · intro v
    exact ⟨_,⟨_,rfl⟩,obs.mpr v,h.raw _⟩

theorem Faithful.not_indexed (h : Faithful render) : ¬ IG.Indexed (graph render) :=
  Machine.annotation_not_indexed _ _ observer h.machine

theorem not_indexed : ¬ IG.Indexed language :=
  faithful.not_indexed

end CM.Surface
