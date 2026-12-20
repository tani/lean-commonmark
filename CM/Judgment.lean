import CM.Base

/-!
# Two combinators of the attribute grammar

`First rs x y` selects a production ordered by priority. A later production
has a negative premise for every preceding production. `Each R` lifts a
nonterminal to a sequence, preserving order and the inherited environment.
This file gives the inference rules and proves their executable readings.
-/

namespace CM
variable {ι ο : Type}

inductive First : List (Rule ι ο) → ι → ο → Prop
  | hit {r : Rule ι ο} {rs x y} :
      r.match? x = some y → First (r :: rs) x y
  | skip {r : Rule ι ο} {rs x y} :
      r.match? x = none → First rs x y → First (r :: rs) x y

theorem first_iff {rs : List (Rule ι ο)} {x y} :
    First rs x y ↔ derive rs x = some y := by
  constructor
  · intro h
    induction h with
    | hit e => simp [derive, e]
    | skip e _ ih => simpa [derive, e] using ih
  · induction rs with
    | nil => simp [derive]
    | cons r rs ih =>
      cases h : r.match? x with
      | none =>
        intro e
        exact .skip h (ih (by simpa [derive, h] using e))
      | some z =>
        intro e
        simp [derive, h] at e
        exact .hit (e ▸ h)

theorem First.functional {rs : List (Rule ι ο)} {x y z}
    (h : First rs x y) (k : First rs x z) : y = z :=
  Option.some.inj ((first_iff.mp h).symm.trans (first_iff.mp k))

/-- Instrumentation chooses the same production as the unlabelled grammar. -/
def fire (rs : List (Rule ι ο)) (x : ι) : Option (String × ο) :=
  rs.findSome? (fun r => (r.match? x).map (fun y => (r.name, y)))

theorem fire_sound (rs : List (Rule ι ο)) (x : ι) :
    (fire rs x).map Prod.snd = derive rs x := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases e : r.match? x <;> simp [fire, derive, e] at ih ⊢
    exact ih

inductive Each (R : ι → ο → Prop) : List ι → List ο → Prop
  | nil : Each R [] []
  | cons {x y xs ys} : R x y → Each R xs ys → Each R (x :: xs) (y :: ys)

theorem each_iff {R : ι → ο → Prop} {f : ι → ο} {xs : List ι}
    (h : ∀ x ∈ xs, ∀ y, R x y ↔ f x = y) (ys : List ο) :
    Each R xs ys ↔ xs.map f = ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h'; cases h'; rfl
    · rintro rfl; exact .nil
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    constructor
    · intro e
      cases e with
      | cons a b => rw [List.map_cons, (hx _).mp a, (hs _).mp b]
    · rintro rfl
      exact .cons ((hx _).mpr rfl) ((hs _).mpr rfl)

end CM
