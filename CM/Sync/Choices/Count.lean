import CM.Sync.Trace
import CM.Whole.Slice

/-!
# Counting on a synchronous track

The stack stores the unmatched signs of the running difference. Both signs
can be pushed, so the partial sums may cross zero in either direction.
A regular marking of the suffix after the first delimiter then lets one
compare a suffix count with a whole-word count.
-/
namespace CM.Sync.Choices
open PEG.Finite

variable {A : Type}

private def bits : Domain Bool := ⟨[false, true], by intro b; cases b <;> simp⟩

private def signed : List Bool → Int
  | [] => 0
  | b :: w => (if b then 1 else -1) + signed w

private theorem signed_append (w v : List Bool) :
    signed (w ++ v) = signed w + signed v := by
  induction w with
  | nil => simp [signed]
  | cons b w ih => simp [signed, ih, Int.add_assoc]

private theorem signed_replicate (n : Nat) (b : Bool) :
    signed (List.replicate n b) = if b then (n : Int) else -(n : Int) := by
  cases b <;> induction n <;> simp [signed, List.replicate_succ, *] <;> omega

private def out : Trace.Action Bool → List Bool
  | .idle => []
  | .push b => [b]
  | .pop b => [!b]

private theorem sound {s : List Bool} {w : List (Trace.Action Bool)}
    (h : Trace.run s w = true) : signed s + signed (w.flatMap out) = 0 := by
  induction w generalizing s with
  | nil => simp [Trace.run] at h; simp [h, signed]
  | cons a w ih =>
    cases a with
    | idle => rw [Trace.run] at h; simpa [out] using ih h
    | push b =>
      rw [Trace.run] at h
      have k := ih h
      simp [out, signed] at k ⊢
      omega
    | pop b =>
      cases s with
      | nil => simp [Trace.run] at h
      | cons c s =>
        simp [Trace.run] at h
        obtain ⟨rfl, h⟩ := h
        have k := ih h
        cases c <;> simp [out, signed] <;> omega

private theorem complete (w : List Bool) (n : Nat) (b : Bool)
    (h : signed (List.replicate n b) + signed w = 0) :
    ∃ u, Trace.run (List.replicate n b) u = true ∧ u.flatMap out = w := by
  induction w generalizing n b with
  | nil =>
    have e : n = 0 := by cases b <;> simp [signed_replicate, signed] at h <;> omega
    subst n
    exact ⟨[], by simp [Trace.run], rfl⟩
  | cons a w ih =>
    cases n with
    | zero =>
      obtain ⟨u, ok, e⟩ := ih 1 a (by simp [signed] at h ⊢; omega)
      exact ⟨.push a :: u, by rw [Trace.run]; exact ok, by simp [out, e]⟩
    | succ n =>
      by_cases ab : a = b
      · subst a
        obtain ⟨u, ok, e⟩ := ih (n+2) b (by
          simp only [List.replicate_succ, signed] at h ⊢
          omega)
        exact ⟨.push b :: u, by rw [Trace.run]; exact ok, by simp [out, e]⟩
      · have flip : (!b) = a := by cases a <;> cases b <;> simp_all
        obtain ⟨u, ok, e⟩ := ih n b (by
          rw [← flip] at h
          cases b <;> simp [List.replicate_succ, signed] at h <;> omega)
        exact ⟨.pop b :: u, by simp [Trace.run, List.replicate_succ, ok],
          by simp [out, e, flip]⟩

private theorem signed_indexed : IG.Indexed (fun w => signed w = 0) := by
  have h : IG.Indexed (fun w => Trace.run ([] : List Bool) w = true) :=
    ⟨_, _, Trace.grammar bits, Trace.grammar_iff bits⟩
  obtain ⟨_, _, g, k⟩ := h.emit out
  refine ⟨_, _, g, fun w => ?_⟩
  rw [k]
  constructor
  · rintro ⟨u, d, rfl⟩
    simpa [signed] using sound d
  · intro e
    exact complete w 0 true (by simp [signed, e])

/-- The first two signs cancel, ensuring a nonerasing morphism. -/
private def packet (u v : A → Nat) (a : A) :=
  true :: false :: (List.replicate (u a) true ++ List.replicate (v a) false)

private theorem packet_sum (u v : A → Nat) (w : List A) :
    signed (w.flatMap (packet u v)) = ((w.map u).sum : Int) - (w.map v).sum := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    rw [List.flatMap_cons, signed_append, ih]
    simp [packet, signed, signed_append, signed_replicate]
    omega

theorem count_indexed (d : Domain A) (u v : A → Nat) :
    IG.Indexed (fun w => (w.map u).sum = (w.map v).sum) := by
  obtain ⟨_, _, g, h⟩ := signed_indexed.preimage_nonempty bits d (packet u v)
    (by intro; simp [packet])
  refine ⟨_, _, g, fun w => ?_⟩
  simp only [h, packet_sum]
  omega

private def tag (cut : A → Bool) : Bool → List A → List (A × Bool)
  | _, [] => []
  | b, a :: w => (a, b) :: tag cut (b || cut a) w

private def erase (z : A × Bool) := [z.1]

private theorem tag_erase (cut : A → Bool) (w : List A) (b : Bool) :
    (tag cut b w).flatMap erase = w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => rw [tag, List.flatMap_cons, ih]; rfl

private def observer (cut : A → Bool) : Whole.Lower.Observer (A × Bool) (Option Bool) where
  states := bits.opt.values
  all := bits.opt.all
  start := some false
  step q z := if q = some z.2 then some (z.2 || cut z.1) else none
  accept q := q ≠ none

private theorem invalid (cut : A → Bool) (w : List (A × Bool)) :
    w.foldl (observer cut).step none = none := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons]
    exact ih

private theorem marked (cut : A → Bool) (w : List (A × Bool)) (b : Bool) :
    w.foldl (observer cut).step (some b) ≠ none ↔
    w = tag cut b (w.flatMap erase) := by
  induction w generalizing b with
  | nil => simp [tag]
  | cons z w ih =>
    obtain ⟨a, c⟩ := z
    rw [List.foldl_cons, List.flatMap_cons]
    change w.foldl (observer cut).step (if some b = some c then some (c || cut a) else none)
        ≠ none ↔ (a, c) :: w = tag cut b (a :: w.flatMap erase)
    by_cases h : b = c
    · subst b
      simp [tag, ih]
    · simp [h, Ne.symm h, invalid, tag]

private theorem mark_iff (cut : A → Bool) (w : List (A × Bool)) :
    (observer cut).guard.run w = true ↔ w = tag cut false (w.flatMap erase) :=
  ((observer cut).guard_iff w).trans (marked cut w false)

private def weighted (u : A → Nat) (z : A × Bool) := if z.2 then u z.1 else 0

private theorem all_weighted (cut : A → Bool) (u : A → Nat) (w : List A) :
    (tag cut true w).map (weighted u) = w.map u := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tag, ih, weighted]

private theorem suffix_sum (cut : A → Bool) (u : A → Nat) (w : List A) :
    ((tag cut false w).map (weighted u)).sum =
    (((w.dropWhile fun a => !(cut a)).drop 1).map u).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases hc : cut a <;> simp [tag, hc, List.dropWhile_cons, all_weighted, ih, weighted]

private theorem total (cut : A → Bool) (v : A → Nat) (w : List A) (b : Bool) :
    (tag cut b w).map (v ∘ Prod.fst) = w.map v := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => simp [tag, ih]

/-- The delimiter itself contributes only to the whole-word sum. If no
delimiter occurs, the suffix is empty. Later delimiters belong to the suffix. -/
theorem suffix_count_indexed (d : Domain A) (cut : A → Bool) (u v : A → Nat) :
    IG.Indexed (fun w => (((w.dropWhile fun a => !(cut a)).drop 1).map u).sum =
      (w.map v).sum) := by
  have counts := count_indexed (d.prod bits) (weighted u) (v ∘ Prod.fst)
  obtain ⟨_, _, g, h⟩ := (counts.filter (observer cut).guard).emit erase
  refine ⟨_, _, g, fun w => ?_⟩
  simp only [h, mark_iff]
  constructor
  · rintro ⟨z, ⟨k, e⟩, hw⟩
    rw [hw] at e
    rw [e, suffix_sum, total] at k
    exact k
  · intro k
    exact ⟨tag cut false w, ⟨by rw [suffix_sum, total]; exact k,
      by rw [tag_erase]⟩, tag_erase _ _ _⟩

end CM.Sync.Choices
