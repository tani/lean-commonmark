import CM.Indexed
import CM.Ext.PEG

/-!
# Finite lists of bounded indexed grammars

The finite terminal alphabet is fixed. A single bound limits all numeric
names and flags, the number of rules and every right-hand side length.
The enumeration is for existence proofs and is never run by the parser.
-/
namespace CM.Meet
open IG PEG.Finite

variable {A X : Type}

private def width (cost : X → Nat) (xs : List X) : Nat :=
  max xs.length (xs.foldr (fun x n => max (cost x) n) 0)

private def letterSize : Nat ⊕ A → Nat
  | .inl x => x
  | .inr _ => 0

private def ruleSize : IG.Rule Nat Nat A → Nat
  | .copy x rhs => max x (width letterSize rhs)
  | .push x y f => max x (max y f)
  | .pop x f rhs => max x (max f (width letterSize rhs))

/-- Maximum of the numeric codes and list lengths in a description. -/
def size (g : Grammar Nat Nat A) : Nat := max g.start (width ruleSize g.rules)

private def rows (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap (fun x => (rows xs n).map (x :: ·))

private def codes (b : Nat) := List.range (b + 1)

private def forms (d : Domain A) (b : Nat) : List (Form Nat A) :=
  rows ((codes b).map Sum.inl ++ d.values.map Sum.inr) b

private def productions (d : Domain A) (b : Nat) : List (IG.Rule Nat Nat A) :=
  (codes b).flatMap fun x =>
    (forms d b).map (.copy x ·) ++ (codes b).flatMap fun f =>
      (codes b).map (fun y => .push x y f) ++ (forms d b).map (.pop x f ·)

/-- Enumerate all bounded grammars, retaining order and repeated rules. -/
noncomputable def menu (d : Domain A) (b : Nat) : List (Grammar Nat Nat A) :=
  (codes b).flatMap fun s => (rows (productions d b) b).map (Grammar.mk s)

private theorem width_le (cost : X → Nat) (xs : List X) (b : Nat) :
    width cost xs ≤ b ↔ xs.length ≤ b ∧ ∀ x ∈ xs, cost x ≤ b := by
  have aux : xs.foldr (fun x n => max (cost x) n) 0 ≤ b ↔ ∀ x ∈ xs, cost x ≤ b := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Nat.max_le,ih]
  rw [width,Nat.max_le,aux]

private theorem mem_rows (xs ys : List X) (b : Nat) :
    ys ∈ rows xs b ↔ ys.length ≤ b ∧ ∀ y ∈ ys, y ∈ xs := by
  induction b generalizing ys with
  | zero => cases ys <;> simp [rows]
  | succ b ih =>
    cases ys with
    | nil => simp [rows]
    | cons y ys =>
      simp [rows,ih]
      exact ⟨fun ⟨a,m,c⟩ => ⟨m,a,c⟩,fun ⟨m,a,c⟩ => ⟨a,m,c⟩⟩

private theorem mem_codes (x b : Nat) : x ∈ codes b ↔ x ≤ b := by
  simp [codes,Nat.lt_succ_iff]

private theorem mem_forms (d : Domain A) (b : Nat) (rhs : Form Nat A) :
    rhs ∈ forms d b ↔ width letterSize rhs ≤ b := by
  have aux (s : Nat ⊕ A) :
      s ∈ (codes b).map Sum.inl ++ d.values.map Sum.inr ↔ letterSize s ≤ b := by
    cases s <;> simp [d.all,letterSize,mem_codes]
  simp only [forms,mem_rows,width_le,aux]

private theorem mem_productions (d : Domain A) (b : Nat) (r : IG.Rule Nat Nat A) :
    r ∈ productions d b ↔ ruleSize r ≤ b := by
  cases r <;> simp [productions,ruleSize,Nat.max_le,mem_codes,mem_forms,and_assoc]
  · constructor
    · rintro ⟨_,a,_,f,_,y,rfl,rfl,rfl⟩
      exact ⟨a,y,f⟩
    · exact fun ⟨a,y,f⟩ => ⟨_,a,_,f,_,y,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨_,a,_,f,_,rhs,rfl,rfl,rfl⟩
      exact ⟨a,f,rhs⟩
    · exact fun ⟨a,f,rhs⟩ => ⟨_,a,_,f,_,rhs,rfl,rfl,rfl⟩

theorem mem_menu (d : Domain A) (b : Nat) (g : Grammar Nat Nat A) :
    g ∈ menu d b ↔ size g ≤ b := by
  cases g
  simp [menu,size,Nat.max_le,mem_codes,mem_rows,mem_productions,width_le]

theorem listed (d : Domain A) (b : Nat) (g : Grammar Nat Nat A)
    (h : size g ≤ b) : g ∈ menu d b := (mem_menu d b g).mpr h

end CM.Meet
