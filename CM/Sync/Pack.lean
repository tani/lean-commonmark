import Std

/-!
# Synchronizing a symbol stream with a fixed number of source positions

A cell contains at most `k` symbols. Splitting visits each copied symbol a
constant number of times and emits exactly one cell per source position,
including empty cells at the end. The alphabet enumeration is only used
to establish finiteness.
-/
namespace CM.Sync.Pack

structure Cell (α : Type) (k : Nat) where
  data : List α
  bound : data.length ≤ k
  deriving DecidableEq

variable {α : Type} {k : Nat}

instance : Inhabited (Cell α k) := ⟨⟨[],Nat.zero_le _⟩⟩

private def fill (k : Nat) : Nat → List α → List (Cell α k) → List (Cell α k)
  | 0, _, acc => acc.reverse
  | n+1, xs, acc =>
    fill k n (xs.drop k) (⟨xs.take k, List.length_take_le k xs⟩ :: acc)

/-- Emit exactly `n` cells, keeping the prefix of length at most `k * n`. -/
def split (k n : Nat) (xs : List α) : List (Cell α k) := fill k n xs []

private theorem fill_length (n : Nat) (xs : List α) (acc : List (Cell α k)) :
    (fill k n xs acc).length = n + acc.length := by
  induction n generalizing xs acc with
  | zero => simp [fill]
  | succ n ih => rw [fill, ih, List.length_cons]; omega

theorem split_length (k n : Nat) (xs : List α) :
    (split k n xs).length = n := by
  simp [split, fill_length]

private theorem unpack_fill (n : Nat) (xs : List α) (acc : List (Cell α k)) :
    (fill k n xs acc).flatMap Cell.data =
      acc.reverse.flatMap Cell.data ++ xs.take (k * n) := by
  induction n generalizing xs acc with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill, ih, List.reverse_cons, List.flatMap_append, Nat.mul_succ,
      Nat.add_comm (k * n), List.take_add]
    simp [List.append_assoc]

theorem unpack_prefix (k n : Nat) (xs : List α) :
    (split k n xs).flatMap Cell.data = xs.take (k * n) := by
  simp [split, unpack_fill]

theorem unpack_split (k n : Nat) (xs : List α) (h : xs.length ≤ k * n) :
    (split k n xs).flatMap Cell.data = xs := by
  rw [unpack_prefix, List.take_of_length_le h]

/-- A finite list suffices even when the individual symbol type has
no computable equality. Duplicates in the supplied alphabet are harmless. -/
noncomputable def alphabet (as : List α) : (k : Nat) → List (Cell α k)
  | 0 => [⟨[], Nat.zero_le _⟩]
  | n+1 =>
    ⟨[], Nat.zero_le _⟩ :: as.flatMap fun a =>
      (alphabet as n).map fun c => ⟨a :: c.data, Nat.succ_le_succ c.bound⟩

theorem mem_alphabet (as : List α) (k : Nat) (h : ∀ a, a ∈ as) (c : Cell α k) :
    c ∈ alphabet as k := by
  induction k with
  | zero =>
    obtain ⟨xs, bound⟩ := c
    cases xs with
    | nil => exact List.mem_cons_self
    | cons a xs => simp at bound
  | succ k ih =>
    obtain ⟨xs, bound⟩ := c
    cases xs with
    | nil => exact List.mem_cons_self
    | cons a xs =>
      rw [alphabet]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a, h a, List.mem_map.mpr ⟨⟨xs, Nat.le_of_succ_le_succ bound⟩, ih _, rfl⟩⟩)

private theorem fill_prefix (n : Nat) (xs : List α) (acc : List (Cell α k)) :
    fill k n xs acc = acc.reverse ++ fill k n xs [] := by
  induction n generalizing xs acc with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill,fill,ih,ih _ [_]]
    simp

/-- The tail-recursive implementation has the usual structural equations. -/
theorem split_zero (k : Nat) (xs : List α) : split k 0 xs = [] := rfl

theorem split_succ (k n : Nat) (xs : List α) :
    split k (n+1) xs =
      ⟨xs.take k,List.length_take_le k xs⟩ :: split k n (xs.drop k) := by
  rw [split,fill,fill_prefix]
  rfl

end CM.Sync.Pack
