import CM.MultiIG
import CM.MultiView

/-!
# Recognition by certificate synthesis and replay

A lexer proposes a leftmost derivation for a string, counting symbols and
splitting rows. It does not check inequalities, syntactic validity or the
presence of the final x line. The generic Aho interpreter must consume the
entire source. Completeness follows because every word in the language has
a successful canonical proposal. The implementation does not call the
CommonMark parser.
-/
namespace CM.MultiIG

private def widths (b c : Char) : Chars → Nat → List Nat → List Nat
  | [], _, acc => acc.reverse
  | x :: xs, j, acc =>
      if x = b then widths b c xs (j+1) acc
      else if x = c then widths b c xs 0 (j :: acc)
      else acc.reverse

private theorem one_line (b c : Char) (ne : c ≠ b) (m : Nat)
    (xs : Chars) (j : Nat) (acc : List Nat) :
    widths b c (List.replicate m b ++ c :: xs) j acc =
    widths b c xs 0 ((j + m) :: acc) := by
  induction m generalizing j with
  | zero => simp [widths, ne]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, widths, if_pos rfl, ih]
    rw [show j + 1 + m = j + (m+1) by omega]

private theorem all_lines (b c : Char) (ne : c ≠ b) (ms : List Nat)
    (endChars : Chars) (hend : ∀ acc, widths b c endChars 0 acc = acc.reverse) (acc : List Nat) :
    widths b c (ms.flatMap (fun m => List.replicate m b ++ [c]) ++ endChars) 0 acc =
      acc.reverse ++ ms := by
  induction ms generalizing acc with
  | nil => simp [hend]
  | cons m ms ih =>
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc, List.singleton_append,
        one_line b c ne, ih]
    simp

/-- The only decision after proposing the rule sequence is certificate replay.
Even malformed input is allowed to receive a proposal. -/
def parse (w : Chars) : Option (List R) :=
  let ns := widths '~' '\n' w 0 []
  let p := cert rawLayout (ns.headD 0) ns.tail
  if raw.check p w then some p else none

theorem parse_sound {w p} (h : parse w = some p) : raw.check p w = true := by
  dsimp only [parse] at h
  split at h
  · cases h; assumption
  · contradiction

private theorem raw_widths (n : Nat) (ms : List Nat) :
    widths '~' '\n' (Multi.source n ms) 0 [] = n :: ms := by
  simpa [Multi.source, ticks, List.append_assoc] using
    all_lines '~' '\n' (by decide) (n::ms) ['x','\n'] (by intro; rfl) []

theorem raw_spell (n : Nat) (ms : List Nat) :
    spell rawLayout n ms = Multi.source n ms := by
  simp [spell, body, rawLayout, Multi.source, ticks, List.append_assoc]
  rfl

theorem parse_complete {n : Nat} {ms : List Nat} (h : 3 ≤ n)
    (bound : ∀ m ∈ ms, m < n) :
    parse (Multi.source n ms) = some (cert rawLayout n ms) := by
  have accepted := cert_valid rawLayout h bound
  rw [raw_spell] at accepted
  unfold parse
  rw [raw_widths]
  exact if_pos accepted

theorem parse_iff (w : Chars) : (parse w).isSome = true ↔ raw.Generates w := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    exact raw.check_sound (parse_sound hp)
  · intro h
    obtain ⟨n,ms,rfl,hn,hb⟩ := (raw_iff w).mp h
    rw [parse_complete hn hb]
    rfl

theorem check_observed (n : Nat) (ms : List Nat) (hn : 3 ≤ n) :
    raw.check (cert rawLayout n ms) (Multi.source n ms) = true ↔
      Multi.Observed (Multi.source n ms) := by
  constructor
  · intro h
    exact ((Multi.raw_observed _).mp ((raw_iff _).mp (raw.check_sound h))).1
  · intro h
    exact parse_sound (parse_complete hn ((Multi.observed_iff n ms hn).mp h))

theorem parse_observed (w : Chars) :
    (parse w).isSome = true ↔
      Multi.Observed w ∧ ∃ n ms, w = Multi.source n ms ∧ 3 ≤ n := by
  rw [parse_iff, raw_iff, Multi.raw_observed]

/-- For the tagged alphabet the proposed opening width is the number of
a's in the entire input. Their position is checked by the Aho rules. -/
def parseTagged (w : Chars) : Option (List R) :=
  let n := w.count 'a'
  let ms := widths 'b' 'c' (w.drop n) 0 []
  let p := cert taggedLayout n ms
  if tagged.check p w then some p else none

theorem parseTagged_sound {w p} (h : parseTagged w = some p) : tagged.check p w = true := by
  dsimp only [parseTagged] at h
  split at h
  · cases h; assumption
  · contradiction

theorem tagged_spell (n : Nat) (ms : List Nat) :
    spell taggedLayout n ms = Multi.tagged n ms := by
  simp [spell, body, taggedLayout, Multi.tagged]
  rfl

private theorem tagged_widths (n : Nat) (ms : List Nat) :
    (Multi.tagged n ms).count 'a' = n ∧ widths 'b' 'c' ((Multi.tagged n ms).drop n) 0 [] = ms := by
  have rest : (ms.flatMap (fun m => List.replicate m 'b' ++ ['c'])).count 'a' = 0 := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.flatMap_cons, List.count_append, ih, Nat.add_zero]
      simp [List.count_eq_zero, List.mem_replicate]
  have h := all_lines 'b' 'c' (by decide) ms [] (by intro; rfl) []
  simp [Multi.tagged, rest, List.drop_append_of_le_length, List.drop_append] at h ⊢
  exact h

theorem parseTagged_complete {n : Nat} {ms : List Nat} (h : 3 ≤ n)
    (bound : ∀ m ∈ ms, m < n) :
    parseTagged (Multi.tagged n ms) = some (cert taggedLayout n ms) := by
  have accepted := cert_valid taggedLayout h bound
  rw [tagged_spell] at accepted
  obtain ⟨a,b⟩ := tagged_widths n ms
  dsimp only [parseTagged]
  rw [a,b]
  exact if_pos accepted

theorem parseTagged_iff (w : Chars) : (parseTagged w).isSome = true ↔ tagged.Generates w := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    exact tagged.check_sound (parseTagged_sound hp)
  · intro h
    obtain ⟨n,ms,rfl,hn,hb⟩ := (tagged_iff w).mp h
    rw [parseTagged_complete hn hb]
    rfl

end CM.MultiIG
