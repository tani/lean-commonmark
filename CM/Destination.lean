import CM.Lex
import CM.PEGProof

/-!
# Bare link destinations, §6.3

An indexed production B[d] recognizes the remainder of a bare destination
at nesting depth d. Escaped punctuation is a single terminal pair. Only
B[0] can end, with lookahead constrained by the continuation. The grammar
below has no counter for consumed length or pending-backslash flag.
-/

namespace CM.Lex

def controlOrSpace (c : Char) : Bool := c.toNat ≤ 32 || c.toNat == 127

def startsPunct : Chars → Bool
  | [] => false
  | c :: _ => asciiPunct c

def boundary : Chars → Bool
  | [] => true
  | c :: _ => controlOrSpace c || c == ')'

inductive Body (rest : Chars) : Nat → Chars → Prop where
  | stop : boundary rest → Body rest 0 []
  | openParen : Body rest (d+1) w → Body rest d ('(' :: w)
  | closeParen : Body rest d w → Body rest (d+1) (')' :: w)
  | escape : asciiPunct c → Body rest d w → Body rest d ('\\' :: c :: w)
  | text : controlOrSpace c = false → c ≠ '(' → c ≠ ')' →
      (c = '\\' → startsPunct (w ++ rest) = false) →
      Body rest d w → Body rest d (c :: w)

/-- The raw spelling precedes entity expansion and backslash decoding. -/
def Bare (xs : Chars) (url : String) (rest : Chars) : Prop :=
  ∃ w, xs = w ++ rest ∧ w ≠ [] ∧ w.head? ≠ some '<' ∧
    Body rest 0 w ∧ url = unescape (String.mk w)

private theorem inert (xs : Chars) (d n : Nat) (h : startsPunct xs = false) :
    balanced xs d n true = balanced xs d n false := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    simp only [startsPunct] at h
    simp [balanced, h]

theorem Body.sound {rest : Chars} {d w} (h : Body rest d w) (i : Nat) :
    balanced (w ++ rest) d i false = some (i + w.length, rest) := by
  induction h generalizing i with
  | stop hb =>
    cases rest with
    | nil => simp [balanced]
    | cons c cs =>
      simp only [boundary, controlOrSpace] at hb
      simp only [List.nil_append, balanced, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.and_true, hb, List.length_nil, Nat.add_zero]
  | openParen _ ih =>
    rw [List.cons_append, balanced]
    change balanced _ _ (i+1) false = some (i + (_ + 1), rest)
    rw [ih]
    congr 2
    omega
  | closeParen _ ih =>
    rw [List.cons_append, balanced]
    change balanced _ _ (i+1) false = some (i + (_ + 1), rest)
    simp only [Nat.add_sub_cancel, ih]
    congr 2
    omega
  | escape hc _ ih =>
    rw [List.cons_append, List.cons_append, balanced]
    change balanced _ _ (i+1) true = _
    rw [balanced]
    simp only [hc, Bool.and_self, ↓reduceIte, ih, List.length_cons]
    congr 2
    omega
  | @text c w d hv hl hr hs _ ih =>
    simp only [controlOrSpace] at hv
    simp only [List.cons_append, balanced, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hv, Bool.false_or, beq_eq_false_iff_ne.mpr hr, beq_eq_false_iff_ne.mpr hl, List.length_cons]
    by_cases eq : c = '\\'
    · rw [beq_iff_eq.mpr eq, inert _ _ _ (hs eq), ih]
      congr 2
      omega
    · rw [beq_eq_false_iff_ne.mpr eq, ih]
      congr 2
      omega

private theorem recover {xs ys : Chars} {d i n : Nat}
    (h : balanced xs d i false = some (n,ys)) :
    ∃ w, xs = w ++ ys ∧ n = i + w.length ∧ Body ys d w := by
  cases xs with
  | nil =>
    simp only [balanced] at h
    split at h
    · rename_i hd
      simp at hd h
      subst d
      exact ⟨[], h.2.symm, h.1.symm, .stop (by rw [h.2]; rfl)⟩
    · contradiction
  | cons c xs =>
    simp only [balanced, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hb
      split at h
      · rename_i hd
        simp at hd h
        subst d
        refine ⟨[], h.2, h.1.symm, .stop ?_⟩
        rw [← h.2]
        simpa [boundary, controlOrSpace] using hb
      · contradiction
    · rename_i hkeep
      split at h
      · rename_i ho
        simp at ho
        subst c
        obtain ⟨w, eq, hn, hw⟩ := recover h
        exact ⟨'(' :: w, by simp [eq], by simp; omega, .openParen hw⟩
      · rename_i ho
        split at h
        · rename_i hc
          simp at hc
          subst c
          cases d with
          | zero => simp at hkeep
          | succ d =>
            simp only [Nat.add_sub_cancel] at h
            obtain ⟨w, eq, hn, hw⟩ := recover h
            exact ⟨')' :: w, by simp [eq], by simp; omega, .closeParen hw⟩
        · rename_i hc
          by_cases es : c = '\\' ∧ startsPunct xs = true
          · obtain ⟨rfl, he⟩ := es
            cases xs with
            | nil => contradiction
            | cons a zs =>
              simp only [startsPunct] at he
              rw [beq_self_eq_true, balanced] at h
              simp only [he, Bool.and_self, ↓reduceIte] at h
              obtain ⟨w, eq, hn, hw⟩ := recover h
              exact ⟨'\\' :: a :: w, by simp [eq], by simp; omega, .escape he hw⟩
          · have hs : c = '\\' → startsPunct xs = false := by
              intro hslash
              simpa using fun e => es ⟨hslash,e⟩
            have h' : balanced xs d (i+1) false = some (n,ys) := by
              by_cases hslash : c = '\\'
              · rwa [beq_iff_eq.mpr hslash, inert _ _ _ (hs hslash)] at h
              · rwa [beq_eq_false_iff_ne.mpr hslash] at h
            obtain ⟨w, eq, hn, hw⟩ := recover h'
            simp at ho hc
            have hv : controlOrSpace c = false := by
              simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_and, Bool.or_false] at hkeep
              simpa [controlOrSpace] using hkeep
            exact ⟨c :: w, by simp [eq], by simp; omega,
              .text hv ho hc (by rw [← eq]; exact hs) hw⟩
termination_by xs.length
decreasing_by all_goals subst_vars <;> simp <;> omega

theorem bare_iff {xs rest : Chars} {url : String} :
    bare xs = some (url, rest) ↔ Bare xs url rest := by
  constructor
  · intro h
    simp only [bare, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hh, n, _, hs, _, hn, hu, rfl⟩ := h
    obtain ⟨w, eq, len, hw⟩ := recover hs
    simp [guard] at hn hh
    have hne : w ≠ [] := by intro he; simp [he] at len; omega
    subst xs
    refine ⟨w, rfl, hne, ?_, hw, ?_⟩
    · simpa [List.head?_append, hne] using hh
    · rw [← hu, len, Nat.zero_add, List.take_left]
  · rintro ⟨w, rfl, hne, hh, hw, rfl⟩
    have hlen : 0 < w.length := List.length_pos_iff.mpr hne
    simp [bare, List.head?_append, hne, hh, guard, hw.sound 0, hlen]

/-- Combine the two destination productions. Their first-character guards
are disjoint, so their logical disjunction needs no priorities. -/
def angleBody : PEG :=
  .star (.alt escaped (.except (.oneOf "<>\n")))

def Angle (xs : Chars) (url : String) (rest : Chars) : Prop :=
  ∃ w, xs = '<' :: (w ++ '>' :: rest) ∧
    PEG.Judges angleBody (w ++ '>' :: rest) (some (w.length, '>' :: rest)) ∧
    url = unescape (String.mk w)

private theorem char_tail {c : Char} {xs ys : Chars} :
    (PEG.ch c).tail? xs = some ys ↔ xs = c :: ys := by
  cases xs with
  | nil => simp [PEG.tail?, PEG.run, PEG.ch]
  | cons a as =>
    by_cases he : a = c
    · simp [PEG.tail?, PEG.run, PEG.ch, he]
    · simp [PEG.tail?, PEG.run, PEG.ch, he]

private theorem reading {p : PEG} {xs ys : Chars} {s : String} :
    p.capture xs = some (s,ys) ↔
    ∃ w, xs = w ++ ys ∧ PEG.Judges p xs (some (w.length, ys)) ∧ s = String.mk w := by
  simp only [PEG.capture, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, PEG.judges_iff]
  constructor
  · rintro ⟨n, _, h, rfl, rfl⟩
    obtain ⟨hl, hd⟩ := PEG.run_sound p h
    exact ⟨xs.take n, by rw [← hd, List.take_append_drop],
      by rw [List.length_take, Nat.min_eq_left (by omega)]; exact h, rfl⟩
  · rintro ⟨w, rfl, h, rfl⟩
    exact ⟨w.length, _, h, by rw [List.take_left], rfl⟩

theorem angled_iff {xs rest : Chars} {url : String} :
    angled xs = some (url, rest) ↔ Angle xs url rest := by
  change delimited '<' '>' angleBody xs = _ ↔ _
  simp only [delimited, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, char_tail, reading]
  constructor
  · rintro ⟨_, rfl, _, _, ⟨w, rfl, h, rfl⟩, _, rfl, rfl, rfl⟩
    exact ⟨w, rfl, h, rfl⟩
  · rintro ⟨w, rfl, h, rfl⟩
    exact ⟨_, rfl, _, _, ⟨w, rfl, h, rfl⟩, _, rfl, rfl, rfl⟩

theorem destination_iff {xs rest : Chars} {url : String} :
    destination xs = some (url, rest) ↔ Angle xs url rest ∨ Bare xs url rest := by
  simp only [destination, derive, List.findSome?_cons, rule, ← angled_iff, ← bare_iff]
  cases ha : angled xs with
  | none => cases bare xs <;> simp
  | some a =>
    obtain ⟨u, ys⟩ := a
    obtain ⟨w, rfl, _⟩ := angled_iff.mp ha
    have hb : bare ('<' :: (w ++ '>' :: ys)) = none := rfl
    simp [hb]

end CM.Lex

namespace CM
/-- A label's length bound applies to its source spelling, before case
folding and whitespace collapse. Bracket escapes remain part of the key. -/
def Label (xs : Chars) (key : String) (rest : Chars) : Prop :=
  ∃ w, xs = '[' :: (w ++ ']' :: rest) ∧ w.length ≤ 999 ∧
    PEG.Judges Lex.labelBody (w ++ ']' :: rest) (some (w.length, ']' :: rest)) ∧
    key = normalizeLabel (String.mk w) ∧ key.isEmpty = false

theorem label_iff {xs rest : Chars} {key : String} :
    label xs = some (key, rest) ↔ Label xs key rest := by
  constructor
  · intro h
    unfold label at h
    split at h
    · rename_i cs
      obtain ⟨⟨m, tail⟩, hr, hk⟩ := Option.bind_eq_some.mp h
      split at hk
      · rename_i n zs heq
        cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨_, hn, _, hkey, rfl, rfl⟩ := hk
        obtain ⟨hl, hd⟩ := PEG.run_sound _ hr
        have he : cs = cs.take m ++ ']' :: zs := by rw [← hd, List.take_append_drop]
        have hw : (cs.take m).length = m := by rw [List.length_take, Nat.min_eq_left (by omega)]
        refine ⟨cs.take m, congrArg (List.cons '[') he, ?_, ?_, rfl, ?_⟩
        · simpa [hw, guard] using hn
        · rw [← he, hw, PEG.judges_iff]; exact hr
        · simpa [guard] using hkey
      · contradiction
    · contradiction
  · rintro ⟨w, rfl, hn, h, rfl, hne⟩
    simp [label, PEG.judges_iff.mp h, hn, guard, hne]

end CM
