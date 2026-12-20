import CM.Meet.Hull
import CM.Meet.Strict
import CM.Meet.Stacks
import CM.Meet.Branches

/-!
# Intersections for the complete CommonMark graph

The target throughout is `CM.Sync.language`, with no change to the
alphabet, syntax tree, reference table or parser. For an exact countable
intersection see `countable`. For the fixed finite question see `finite_iff`,
`unique_iff` and `stabilizes_iff`. None asserts that the needed bound exists.
-/
namespace CM.Meet
open IG Sync Sync.Choices

/-- Erasure alone leaves all raw words, including the empty one. -/
theorem raw_indexed :
    Indexed (fun xs : Chars => ∃ w, language w ∧ source w = xs) := by
  let d : PEG.Finite.Domain Char := ⟨IG.Classes.chars,IG.Classes.mem_chars⟩
  obtain ⟨N,F,g,h⟩ := Indexed.regularTest d (Probe.const true)
  exact ⟨N,F,g,fun xs => ⟨fun _ => ⟨_,⟨xs,rfl⟩,source_eq xs⟩,fun _ => (h xs).mpr rfl⟩⟩

/-- One explicit sequence of ordinary indexed languages suffices.
The two fixed controls in `limit` can be omitted when taking all lengths. -/
theorem countable :
    (∀ n, Indexed (firstFactor n)) ∧
    (∀ w, language w ↔ ∀ n, firstFactor n w) ∧
    (∀ ns : List Nat, ∃ w, (∀ n ∈ ns, firstFactor n w) ∧ ¬ language w) := by
  refine ⟨fun n => (factors n).1,fun w => ⟨fun h n => (covers (n := n) h).1,?_⟩,?_⟩
  · intro all
    exact (guard_iff _ w).mp (all w.length).2 (Nat.le_refl _)
  · intro ns
    obtain ⟨w,_,_,good,bad⟩ := no_finite_subfamily ns
    exact ⟨w,good,bad⟩

/-- All members can be ordinary Aho grammars on the same types.
Their rules are finite lists. No acceptance predicate appears in a rule. -/
theorem grammars :
    ∃ G : Nat → IG.Grammar Nat Nat Letter,
      (∀ w, language w ↔ ∀ n, (G n).Generates w) ∧
      (∀ ns : List Nat, ∃ w, (∀ n ∈ ns, (G n).Generates w) ∧ ¬language w) := by
  have many := fun n => indexed_nat (countable.1 n)
  let G := fun n => Classical.choose (many n)
  have eq (n) (w : Word) : (G n).Generates w ↔ firstFactor n w :=
    Classical.choose_spec (many n) w
  refine ⟨G,fun w => ?_,fun ns => ?_⟩
  · simp only [eq,countable.2.1 w]
  · obtain ⟨w,h,bad⟩ := countable.2.2 ns
    exact ⟨w,fun n m => (eq n w).mpr (h n m),bad⟩

/-- One budget handles arbitrarily long literals matching any given
fixed run pattern. This is a bound per pattern, not per input length. -/
theorem binary_exact (pattern : Chars) :
    ∃ b, ∀ w, (Binary.guard pattern).run w = true → (hull b w ↔ language w) := by
  obtain ⟨b,all⟩ := optimal (Binary.branch pattern) (fun xs _ _ => ⟨xs,rfl⟩)
  refine ⟨b,fun w ok => ⟨fun h => ?_,hull_covers⟩⟩
  obtain ⟨d,p⟩ := (Binary.guard_iff _ _).mp ok
  exact all w h d p

/-- The finite question can be posed without guessing the numbers of
grammars, derivation lengths, or how to split up the parser's passes. -/
theorem criterion :
    FiniteMeet language ↔
      ∃ b, ∀ v w, Collision v w →
        ∃ g : Machine Letter, size g ≤ b ∧
          (∀ xs : Chars, xs.length ≤ w.length → g.Generates (annotate xs)) ∧
          ¬ (g.Generates v ∧ g.Generates w) :=
  finite_iff

end CM.Meet
