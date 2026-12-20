import CM.Ext.Language

/-!
# The exact end of a PEG match is a regular marked position

The marker is invisible to the expression, including its negative
lookaheads. The automaton supplies a one-bit observation to the general
suffix machine exactly where the marker occurs. Empty matches, matches at
EOF, and greedy choices that pass the proposed cut are distinguishable.
-/
namespace CM.PEG.Boundary
open IG Finite

abbrev Word := List (Option Char)
def mark (u z : Chars) : Word := u.map some ++ none :: z.map some

theorem erase (u z : Chars) : (mark u z).flatMap Option.toList = u ++ z := by
  have h (v : Chars) : (v.map some).flatMap Option.toList = v := by
    induction v <;> simp_all
  simp [mark,h]

/-- The executable test erases the marker and calls the ordinary recognizer once. -/
def check (p : PEG) (w : Word) : Bool :=
  let xs := w.flatMap Option.toList
  match p.run xs with
  | none => false
  | some (n,z) => w == mark (xs.take n) z

theorem check_iff (p : PEG) (w : Word) :
    check p w = true ↔ ∃ u z, w = mark u z ∧ p.run (u ++ z) = some (u.length,z) := by
  constructor
  · unfold check
    dsimp only
    cases h : p.run (w.flatMap Option.toList) with
    | none => simp
    | some a =>
      obtain ⟨n,z⟩ := a
      intro hw
      let xs := w.flatMap Option.toList
      have hs := run_sound p h
      have he : xs.take n ++ z = xs := by rw [← hs.2,List.take_append_drop]
      refine ⟨xs.take n,z,eq_of_beq hw,?_⟩
      rw [he,List.length_take,Nat.min_eq_left (by unfold xs; omega)]
      exact h
  · rintro ⟨u,z,rfl,h⟩
    simp [check,erase,h]

private def bits : Domain Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

-- The first component counts markers (0, 1, or invalid), the next records
-- whether the current position is marked.
private abbrev S (a : Machine Bool) := Option Bool × Bool × a.Q

private def bump : Option Bool → Option Bool
  | some false => some true
  | _ => none

private def dfa (a : Machine Bool) : Look.DFA (S a) (Option Char) :=
  let d := bits.opt.prod (bits.prod a.states)
  ⟨d.values,d.all,fun c s => match c with
    | none => (bump s.1,true,s.2.2)
    | some x => (s.1,false,a.step x s.2.1 s.2.2),
    (some false,false,a.eof)⟩

private def accept (a : Machine Bool) (s : S a) : Bool :=
  s.1 == some true && finish s.2.1 (a.out s.2.2) == some true

private theorem shape (a : Machine Bool) (w : Word) :
    ((dfa a).run w).1 = some false → ∃ z : Chars, w = z.map some := by
  induction w with
  | nil => exact fun _ => ⟨[],rfl⟩
  | cons c w ih =>
    rw [Look.DFA.run_cons]
    cases c with
    | none =>
      change bump ((dfa a).run w).1 = some false → _
      cases ((dfa a).run w).1 with
      | none => simp [bump]
      | some b => cases b <;> simp [bump]
    | some c =>
      intro h
      obtain ⟨z,rfl⟩ := ih h
      exact ⟨c :: z,rfl⟩

private theorem split_word (a : Machine Bool) (w : Word) :
    ((dfa a).run w).1 = some true → ∃ u z, w = mark u z := by
  induction w with
  | nil => change (some false : Option Bool) = some true → _; simp
  | cons c w ih =>
    rw [Look.DFA.run_cons]
    cases c with
    | none =>
      intro h
      have e : ((dfa a).run w).1 = some false := by
        change bump ((dfa a).run w).1 = some true at h
        revert h
        cases ((dfa a).run w).1 with
        | none => simp [bump]
        | some b => cases b <;> simp [bump]
      obtain ⟨z,rfl⟩ := shape a w e
      exact ⟨[],z,rfl⟩
    | some c =>
      intro h
      obtain ⟨u,z,rfl⟩ := ih h
      exact ⟨c :: u,z,rfl⟩

private def atLength (z xs : Chars) : Bool := decide (xs.length = z.length)

private theorem no_marker (a : Machine Bool) (z xs : Chars) (h : xs.length ≤ z.length) :
    (dfa a).run (xs.map some) = (some false,false,a.scan (atLength z) xs) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.length_cons] at h
    rw [List.map_cons,Look.DFA.run_cons,ih (by omega),Machine.scan]
    have e : atLength z xs = false := by simp [atLength]; omega
    rw [e]; rfl

private theorem marked (a : Machine Bool) (u z : Chars) :
    (dfa a).run (mark u z) = (some true,atLength z (u ++ z),a.scan (atLength z) (u ++ z)) := by
  induction u with
  | nil =>
    change (dfa a).run (none :: z.map some) = _
    rw [Look.DFA.run_cons,no_marker a z z (Nat.le_refl _)]
    simp only [List.nil_append,atLength,decide_true]
    rfl
  | cons c u ih =>
    change (dfa a).run (some c :: mark u z) = _
    rw [Look.DFA.run_cons,ih,List.cons_append,Machine.scan]
    have e : atLength z (c :: (u ++ z)) = false := by simp [atLength]; omega
    rw [e]; rfl

private theorem marked_iff {p : PEG} {a : Machine Bool} (ha : Correct p a) (u z : Chars) :
    accept a ((dfa a).run (mark u z)) = true ↔ p.run (u ++ z) = some (u.length,z) := by
  rw [marked]
  simp only [accept,ha (atLength z) (u ++ z),finish_eq,suffix,beq_self_eq_true,Bool.true_and,beq_iff_eq]
  cases h : p.run (u ++ z) with
  | none => simp
  | some r =>
    obtain ⟨n,ys⟩ := r
    obtain ⟨len,tail⟩ := run_sound p h
    rw [List.length_append] at len
    change some (atLength z ys) = some true ↔ some (n,ys) = some (u.length,z)
    simp only [Option.some.injEq,Prod.mk.injEq,atLength,decide_eq_true_eq]
    constructor
    · intro eq
      have e : n = u.length := by omega
      rw [e,List.drop_left] at tail
      exact ⟨e,tail.symm⟩
    · rintro ⟨_,rfl⟩; rfl

def probe (p : PEG) : Probe (Option Char) Bool :=
  ⟨check p,by
    obtain ⟨a,ha⟩ := machine p bits
    refine ⟨S a,dfa a,accept a,fun w => Bool.eq_iff_iff.mpr ?_⟩
    rw [check_iff]
    constructor
    · intro h
      obtain ⟨u,z,rfl⟩ := split_word a w (eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1)
      exact ⟨u,z,rfl,(marked_iff ha u z).mp h⟩
    · rintro ⟨u,z,rfl,h⟩
      exact (marked_iff ha u z).mpr h⟩

/-- Guess a position via an indexed language, check the exact PEG match
in its original context, then hide the marker. -/
theorem indexed {L : Lang (Option Char)} (h : Indexed L) (p : PEG) :
    Indexed (fun xs => ∃ u z, xs = u ++ z ∧ L (mark u z) ∧
      Judges p xs (some (u.length,z))) := by
  obtain ⟨_,_,g,hg⟩ := (h.filter (probe p)).emit Option.toList
  refine ⟨_,_,g,fun xs => ?_⟩
  rw [hg]
  simp only [probe,check_iff,judges_iff]
  constructor
  · rintro ⟨_,⟨hl,u,z,rfl,hp⟩,rfl⟩
    rw [erase]
    exact ⟨u,z,rfl,hl,hp⟩
  · rintro ⟨u,z,rfl,hl,hp⟩
    exact ⟨mark u z,⟨hl,u,z,rfl,hp⟩,erase u z⟩

end CM.PEG.Boundary
