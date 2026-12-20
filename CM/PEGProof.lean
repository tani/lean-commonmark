import CM.PEG

/-!
# Declarative semantics of lexical parsing expressions

`Judges p xs r` has independent inference rules for success, failure and
ordered choice. Its star rule refers to another judgment on the remaining
suffix, with no recursion counter. `judges_iff` proves soundness and
completeness of the executable recognizer with respect to these rules.
-/

namespace CM.PEG

def addCount (n : Nat) (r : Result) : Result :=
  r.map fun (m, ys) => (n + m, ys)

inductive Judges : PEG → Chars → Result → Prop where
  | empty : Judges .eps xs (some (0, xs))
  | atEnd : Judges (.test name f) [] none
  | pass : f c = true → Judges (.test name f) (c :: xs) (some (1, xs))
  | reject : f c = false → Judges (.test name f) (c :: xs) none
  | seqFail : Judges p xs none → Judges (.seq p q) xs none
  | seqThen : Judges p xs (some (n, ys)) → Judges q ys r →
      Judges (.seq p q) xs (addCount n r)
  | first : Judges p xs (some a) → Judges (.alt p q) xs (some a)
  | fallback : Judges p xs none → Judges q xs r → Judges (.alt p q) xs r
  | stop : Judges p xs none → Judges (.star p) xs (some (0, xs))
  | nullable : Judges p xs (some (0, ys)) → Judges (.star p) xs (some (0, xs))
  | more : Judges p xs (some (n+1, ys)) → Judges (.star p) ys r →
      Judges (.star p) xs (addCount (n+1) r)
  | negPass : Judges p xs none → Judges (.neg p) xs (some (0, xs))
  | negFail : Judges p xs (some a) → Judges (.neg p) xs none

private theorem repeat_stop {p : PEG} {xs : Chars} (fuel : Chars) (n : Nat)
    (stop : ¬∃ m ys, p.run xs = some (m+1,ys)) :
    repeatWith p.run fuel n xs = some (n,xs) := by
  cases fuel with
  | nil => rfl
  | cons c cs =>
    cases h : p.run xs with
    | none => simp [repeatWith, h]
    | some r =>
      obtain ⟨m, ys⟩ := r
      cases m with
      | zero => simp [repeatWith, h]
      | succ m => exact False.elim (stop ⟨m, ys, h⟩)

/-- The evaluator's structural counter cannot affect the result once
it covers the remaining input. The accumulator contributes additively. -/
private theorem repeat_shift (p : PEG) (xs f g : Chars) (a b : Nat)
    (hf : xs.length ≤ f.length) (hg : xs.length ≤ g.length) :
    repeatWith p.run f (a+b) xs = addCount a (repeatWith p.run g b xs) := by
  by_cases step : ∃ m ys, p.run xs = some (m+1,ys)
  · obtain ⟨m, ys, hm⟩ := step
    have hlen := (run_sound p hm).1
    cases f with
    | nil => simp only [List.length_nil] at hf; omega
    | cons _ f =>
      cases g with
      | nil => simp only [List.length_nil] at hg; omega
      | cons _ g =>
        simp only [List.length_cons] at hf hg
        simp only [repeatWith, hm, Nat.add_assoc a b (m+1)]
        exact repeat_shift p ys f g a (b + (m+1)) (by omega) (by omega)
  · rw [repeat_stop f _ step, repeat_stop g _ step]
    rfl
termination_by xs.length
decreasing_by omega

theorem star_unfold (p : PEG) (xs : Chars) :
    (star p).run xs =
    match p.run xs with
    | some (n+1, ys) => addCount (n+1) ((star p).run ys)
    | _ => some (0,xs) := by
  cases h : p.run xs with
  | none =>
    apply repeat_stop
    simp [h]
  | some r =>
    obtain ⟨n, ys⟩ := r
    cases n with
    | zero =>
      apply repeat_stop
      simp [h]
    | succ n =>
      have hl := (run_sound p h).1
      cases xs with
      | nil => simp only [List.length_nil] at hl; omega
      | cons c cs =>
        simp only [List.length_cons] at hl
        simp only [run, repeatWith, h, Nat.zero_add]
        exact repeat_shift p ys cs ys (n+1) 0 (by omega) (by omega)

private theorem seq_unfold {p : PEG} (q : PEG) {xs ys n}
    (h : p.run xs = some (n,ys)) : (seq p q).run xs = addCount n (q.run ys) := by
  cases hq : q.run ys <;> simp [run, chain, h, hq, addCount]

theorem Judges.sound {p : PEG} {xs r} (h : Judges p xs r) : p.run xs = r := by
  induction h with
  | empty | atEnd => rfl
  | pass hc | reject hc => simp [run, hc]
  | seqFail _ ih => simp [run, chain, ih]
  | seqThen _ _ ih₁ ih₂ => rw [seq_unfold _ ih₁, ih₂]
  | first _ ih => simp [run, ih]
  | fallback _ _ ih₁ ih₂ => simp [run, ih₁, ih₂]
  | stop _ ih | nullable _ ih => rw [star_unfold, ih]
  | more _ _ ih₁ ih₂ => rw [star_unfold, ih₁]; exact congrArg (addCount _) ih₂
  | negPass _ ih | negFail _ ih => simp [run, ih]

private theorem star_complete {p : PEG} (child : ∀ xs, Judges p xs (p.run xs))
    (xs : Chars) : Judges (star p) xs ((star p).run xs) := by
  rw [star_unfold]
  have hx := child xs
  cases h : p.run xs with
  | none => rw [h] at hx; exact .stop hx
  | some r =>
    obtain ⟨n, ys⟩ := r
    rw [h] at hx
    cases n with
    | zero => exact .nullable hx
    | succ n =>
      have := (run_sound p h).1
      exact .more hx (star_complete child ys)
termination_by xs.length
decreasing_by omega

theorem complete (p : PEG) (xs : Chars) : Judges p xs (p.run xs) := by
  induction p generalizing xs with
  | eps => exact .empty
  | test name f =>
    cases xs with
    | nil => exact .atEnd
    | cons c cs =>
      cases h : f c with
      | false => simp only [run, h, Bool.false_eq_true, ↓reduceIte]; exact .reject h
      | true => simp only [run, h, ↓reduceIte]; exact .pass h
  | seq p q hp hq =>
    have hx := hp xs
    cases h : p.run xs with
    | none =>
      rw [h] at hx
      simp [run, chain, h]
      exact .seqFail hx
    | some r =>
      obtain ⟨n, ys⟩ := r
      rw [h] at hx
      rw [seq_unfold _ h]
      exact .seqThen hx (hq ys)
  | alt p q hp hq =>
    have hx := hp xs
    cases h : p.run xs with
    | none =>
      rw [h] at hx
      simp [run, h]
      exact .fallback hx (hq xs)
    | some r =>
      rw [h] at hx
      simp [run, h]
      exact .first hx
  | star p hp => exact star_complete hp xs
  | neg p hp =>
    have hx := hp xs
    cases h : p.run xs with
    | none =>
      rw [h] at hx
      simp [run, h]
      exact .negPass hx
    | some r =>
      rw [h] at hx
      simp [run, h]
      exact .negFail hx

theorem judges_iff {p : PEG} {xs r} : Judges p xs r ↔ p.run xs = r :=
  ⟨Judges.sound, fun eq => eq ▸ complete p xs⟩

theorem Judges.deterministic {p : PEG} {xs r s}
    (h : Judges p xs r) (k : Judges p xs s) : r = s :=
  h.sound.symm.trans k.sound

end CM.PEG
