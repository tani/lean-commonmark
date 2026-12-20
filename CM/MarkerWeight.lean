import CM.BlockProof

/-! Every successful quote or list marker consumes at least one character
other than a space or tab. Partly stripping a tab cannot increase this measure. -/

namespace CM.BlockGrammar

def weight (xs : Chars) := (xs.filter (fun c => !space c)).length

private theorem weight_spaces (xs : Chars) (n : Nat) :
    weight (List.replicate n ' ' ++ xs) = weight xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    simp [weight, space]

private theorem strip_columns_weight (xs : Chars) (col n : Nat) :
    weight (stripColumns col n xs).chars = weight xs := by
  induction xs generalizing col n with
  | nil => rfl
  | cons c cs ih =>
    rw [stripColumns]
    split
    · rfl
    · rename_i h
      have hs : space c = true := by
        cases hp : space c <;> simp_all
      have hw : weight (c :: cs) = weight cs := by simp [weight, hs]
      rw [hw]
      dsimp only
      split
      · exact weight_spaces _ _
      · exact ih _ _

theorem strip_weight (l : Line) (n : Nat) :
    weight (l.strip n).chars = weight l.chars :=
  strip_columns_weight l.chars l.col n

theorem drop_weight (xs : Chars) (n : Nat) : weight (xs.drop n) ≤ weight xs := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.drop_succ_cons]
      refine Nat.le_trans (ih xs) ?_
      cases h : space x <;> simp [weight, h]

private theorem bind_hit {α β : Type} {x : Option α} {f : α → Option β} {z : β}
    (h : (x >>= f) = some z) : ∃ y, x = some y ∧ f y = some z := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y, rfl, h⟩

theorem quote_weight {l child : Line} (h : quoteMarker l = some child) :
    weight child.chars < weight l.chars := by
  unfold quoteMarker at h
  obtain ⟨_, hg, h⟩ := bind_hit h
  have e : ((l.strip 3).skip 1).strip 1 = child := Option.some.inj h
  subst child
  rw [strip_weight, ← strip_weight l 3]
  unfold Line.skip
  cases hc : (l.strip 3).chars with
  | nil => simp [guard, hc] at hg
  | cons c cs =>
    by_cases hs : c = '>'
    · subst c
      simp [weight, space]
    · simp [guard, hc, hs] at hg

private theorem marker_decrease (xs : Chars) {d : Char} {start : Option Nat} {n : Nat}
    (h : derive markerRules xs = some (d, start, n)) :
    weight (xs.drop (n+1)) < weight xs := by
  cases xs with
  | nil =>
    have e : derive markerRules [] = none := by rfl
    rw [e] at h
    contradiction
  | cons x xs =>
    have hx : space x = false := by
      by_cases hp : space x = true
      · simp [space] at hp
        rcases hp with rfl | rfl
        · have e : derive markerRules (' ' :: xs) = none := by
            simp [derive, markerRules, rule, guard, List.takeWhile]
            simp (config := { decide := true }) [String.contains, String.any, String.anyAux]
          rw [e] at h
          contradiction
        · have e : derive markerRules ('\t' :: xs) = none := by
            simp [derive, markerRules, rule, guard, List.takeWhile]
            simp (config := { decide := true }) [String.contains, String.any, String.anyAux]
          rw [e] at h
          contradiction
      · simpa using hp
    rw [List.drop_succ_cons]
    exact Nat.lt_of_le_of_lt (drop_weight _ _) (by simp [weight, hx])

theorem item_weight {l : Line} {m : Marker} (h : marker l = some m) :
    weight m.body.chars < weight l.chars := by
  unfold marker at h
  obtain ⟨⟨delim, start, n⟩, h₀, h⟩ := bind_hit h
  obtain ⟨_, _, h⟩ := bind_hit h
  let q := (l.strip 3).skip (n+1)
  let r := q.strip 5
  let gap := if r.blank || r.col - q.col > 4 then 1 else r.col - q.col
  have e : Marker.mk delim start (q.col - l.col + gap) (q.strip gap) = m := Option.some.inj h
  subst m
  dsimp only
  rw [strip_weight, ← strip_weight l 3]
  exact marker_decrease _ h₀

end CM.BlockGrammar
