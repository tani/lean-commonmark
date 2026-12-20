import CM.Base

/-!
# Parsing expressions for the lexical layer

An expression denotes a *prefix* relation. Choice is ordered, repetition is
greedy, and negative lookahead consumes nothing. The only primitive predicate
reads one character. Recursion in the grammar is factored out as Kleene star.
The evaluator returns the length in Unicode scalar values and the unread tail.
-/
namespace CM

inductive PEG where
  | eps
  | test (name : String) (predicate : Char → Bool)
  | seq (left right : PEG)
  | alt (left right : PEG)
  | star (child : PEG)
  | neg (child : PEG)

namespace PEG

def ch (c : Char) := test (String.singleton c) (· == c)
def lit (s : String) := s.toList.foldr (fun c rest => seq (ch c) rest) eps
def any := test "any character" (fun _ => true)
def opt (p : PEG) := alt p eps
def plus (p : PEG) := seq p (star p)
def except (p : PEG) := seq (neg p) any
def eof := neg any
def oneOf (s : String) := test ("one of " ++ s) s.contains

abbrev Result := Option (Nat × Chars)
abbrev Recognizer := Chars → Result

def chain (p q : Recognizer) (xs : Chars) : Result := do
  let (n, ys) ← p xs
  let (m, zs) ← q ys
  return (n + m, zs)

/-- A successful iteration must consume at least one character. Thus it
suffices to count iterations with a second pointer into the original list,
without computing its length. A nullable child stops repetition. -/
def repeatWith (p : Recognizer) : Chars → Nat → Chars → Result
  | [], n, xs => some (n, xs)
  | _ :: fuel, n, xs =>
    match p xs with
    | some (m+1, ys) => repeatWith p fuel (n + (m+1)) ys
    | _ => some (n, xs)

def run : PEG → Recognizer
  | .eps => fun xs => some (0, xs)
  | .test _ p => fun xs =>
    match xs with
    | c :: cs => if p c then some (1, cs) else none
    | [] => none
  | .seq p q => chain p.run q.run
  | .alt p q => fun xs => p.run xs <|> q.run xs
  | .star p => fun xs => repeatWith p.run xs 0 xs
  | .neg p => fun xs => if (p.run xs).isNone then some (0, xs) else none

def tail? (p : PEG) (xs : Chars) : Option Chars := (p.run xs).map Prod.snd

def capture (p : PEG) (xs : Chars) : Option (String × Chars) := do
  let (n, ys) ← p.run xs
  return (String.mk (xs.take n), ys)

end PEG
end CM
namespace CM.PEG

def PrefixSound (p : Recognizer) : Prop :=
  ∀ {xs n ys}, p xs = some (n, ys) → n + ys.length = xs.length ∧ xs.drop n = ys

private theorem repeatWith_sound {p : Recognizer} (hp : PrefixSound p)
    {fuel xs i n ys} (h : repeatWith p fuel i xs = some (n, ys)) :
    ∃ k, n = i + k ∧ k + ys.length = xs.length ∧ xs.drop k = ys := by
  induction fuel generalizing i xs with
  | nil =>
    simp [repeatWith] at h
    exact ⟨0, by simp [h.1, h.2]⟩
  | cons _ fuel ih =>
    cases hstep : p xs with
    | none =>
      simp [repeatWith, hstep] at h
      exact ⟨0, by simp [h.1, h.2]⟩
    | some r =>
      obtain ⟨m, zs⟩ := r
      cases m with
      | zero =>
        simp [repeatWith, hstep] at h
        exact ⟨0, by simp [h.1, h.2]⟩
      | succ m =>
        simp only [repeatWith, hstep] at h
        obtain ⟨h₁, h₂⟩ := hp hstep
        obtain ⟨k, hk, hl, hd⟩ := ih h
        exact ⟨m+1+k, by omega, by omega, by rw [← List.drop_drop, h₂, hd]⟩

/-- Every successful recognition accounts for exactly the prefix it consumed. -/
theorem run_sound (p : PEG) : PrefixSound p.run := by
  induction p with
  | eps => intro xs n ys h; simp [run] at h; simp [← h.1, h.2]
  | test _ f =>
    intro xs n ys h
    cases xs with
    | nil => simp [run] at h
    | cons c cs =>
      by_cases hc : f c
      · simp [run, hc] at h
        simp [← h.1, h.2, Nat.add_comm]
      · simp [run, hc] at h
  | seq p q hp hq =>
    intro xs n ys h
    cases h₁ : p.run xs with
    | none => simp [run, chain, h₁] at h
    | some r =>
      obtain ⟨m, zs⟩ := r
      cases h₂ : q.run zs with
      | none => simp [run, chain, h₁, h₂] at h
      | some s =>
        obtain ⟨k, ws⟩ := s
        simp [run, chain, h₁, h₂] at h
        obtain ⟨hl, hd⟩ := hp h₁
        obtain ⟨hl', hd'⟩ := hq h₂
        rw [← h.1, ← h.2, ← List.drop_drop, hd, hd']
        exact ⟨by omega, rfl⟩
  | alt p q hp hq =>
    intro xs n ys h
    cases h₁ : p.run xs with
    | none => simp [run, h₁] at h; exact hq h
    | some r =>
      simp only [run, h₁] at h
      exact hp (h₁.trans h)
  | star p hp =>
    intro xs n ys h
    simp only [run] at h
    obtain ⟨k, hk, hl, hd⟩ := repeatWith_sound hp h
    simp only [Nat.zero_add] at hk
    exact hk.symm ▸ And.intro hl hd
  | neg p _ =>
    intro xs n ys h
    simp only [run] at h
    split at h
    · simp at h; simp [← h.1, h.2]
    · contradiction
end CM.PEG
namespace CM.PEG

/-- Static lower bound on the size of every successful match. -/
def width : PEG → Nat
  | .test .. => 1
  | .seq p q => width p + width q
  | .alt p q => min (width p) (width q)
  | _ => 0

theorem run_width (p : PEG) {xs n ys} (h : p.run xs = some (n, ys)) : p.width ≤ n := by
  induction p generalizing xs n ys with
  | eps | neg | star => exact Nat.zero_le n
  | test _ f =>
    cases xs with
    | nil => simp [run] at h
    | cons c cs =>
      by_cases hc : f c
      · simp [run, hc] at h
        simp [width, ← h.1]
      · simp [run, hc] at h
  | seq p q hp hq =>
    cases h₁ : p.run xs with
    | none => simp [run, chain, h₁] at h
    | some r =>
      obtain ⟨m, zs⟩ := r
      cases h₂ : q.run zs with
      | none => simp [run, chain, h₁, h₂] at h
      | some s =>
        obtain ⟨k, ws⟩ := s
        simp [run, chain, h₁, h₂] at h
        rw [width, ← h.1]
        exact Nat.add_le_add (hp h₁) (hq h₂)
  | alt p q hp hq =>
    cases h₁ : p.run xs with
    | none =>
      simp [run, h₁] at h
      exact Nat.le_trans (Nat.min_le_right _ _) (hq h)
    | some r =>
      simp only [run, h₁] at h
      exact Nat.le_trans (Nat.min_le_left _ _) (hp (h₁.trans h))

theorem tail_bound {p : PEG} {xs ys} (h : p.tail? xs = some ys) :
    p.width + ys.length ≤ xs.length := by
  cases hr : p.run xs with
  | none => simp [tail?, hr] at h
  | some r =>
    obtain ⟨m, zs⟩ := r
    simp [tail?, hr] at h
    subst zs
    have := (run_sound p hr).1
    have := run_width p hr
    omega

theorem capture_bound {p : PEG} {xs ys s} (h : p.capture xs = some (s,ys)) :
    p.width + ys.length ≤ xs.length := by
  cases hr : p.run xs with
  | none => simp [capture, hr] at h
  | some r =>
    obtain ⟨m, zs⟩ := r
    simp [capture, hr] at h
    rw [← h.2]
    have := (run_sound p hr).1
    have := run_width p hr
    omega

theorem capture_partition {p : PEG} {xs ys s} (h : p.capture xs = some (s,ys)) :
    s.toList ++ ys = xs := by
  cases hr : p.run xs with
  | none => simp [capture, hr] at h
  | some r =>
    obtain ⟨m, zs⟩ := r
    simp [capture, hr] at h
    rw [← h.1, ← h.2, ← (run_sound p hr).2]
    simp
end CM.PEG
namespace CM.PEG
open List
theorem tail_suffix {p : PEG} {xs ys} (h : p.tail? xs = some ys) :
    ys <:+ xs := by
  cases hr : p.run xs with
  | none => simp [tail?, hr] at h
  | some r =>
    obtain ⟨m, zs⟩ := r
    simp [tail?, hr] at h
    rw [← h, ← (run_sound p hr).2]
    exact List.drop_suffix _ _
end CM.PEG
