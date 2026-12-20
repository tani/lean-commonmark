import CM.Fence
import CM.Judgment
/-!
A source-level restriction. Take four lines, the first three consisting of
tilde runs, the last containing x. Ask if a fenced block opened on line 1
consumes line 2 as body, closes at line 3, and leaves line 4 unread.
The witnesses below use the actual CommonMark opening and continuation rules.
-/
namespace CM
open BlockGrammar
def fLine (n : Nat) : Line := ⟨ticks n, 0⟩
def fHeader (n : Nat) : Fence := ⟨'~', n, 0, unescape "".trim⟩
def fSource (n m k : Nat) : Source := #[ticks n, ticks m, ticks k, ['x']]

private theorem allTildes (n : Nat) : (ticks n).takeWhile (· == '~') = ticks n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ticks, List.replicate_succ, List.takeWhile] at ih ⊢

private theorem stripTicks (n d : Nat) : (fLine n).strip d = fLine n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Line.mk ('~' :: ticks n) 0).strip d = _
    rfl

theorem fence_closes (n m : Nat) : (fHeader n).closes (fLine m) = decide (n ≤ m) := by
  simp only [Fence.closes, stripTicks]
  simp only [fLine, fHeader, allTildes]
  simp [ticks]

theorem fence_opens (n : Nat) (h : 3 ≤ n) :
    opening ⟨fLine n, none⟩ false = .fence (fHeader n) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  simp only [opening, stripTicks]
  suffices H : First openingRules ⟨⟨fLine (t+3), none⟩, ticks (t+3), 0, false⟩
      (.fence (fHeader (t+3))) by
    change (derive openingRules ⟨⟨fLine (t+3), none⟩, ticks (t+3), 0, false⟩).getD _ = _
    rw [first_iff.mp H]
    rfl
  unfold openingRules
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.hit ?_))))
  have hhead : (ticks (t+3)).head? = some '~' := rfl
  simp only [rule, hhead, Option.bind_eq_bind, Option.bind, allTildes]
  simp [ticks, guard, fHeader]

def payload (m : Nat) := String.mk (ticks m) ++ "\n"

theorem literal_step (n : Nat) (src : Source) (fuel i : Nat) (out : Array String) :
    literalBody (.fence (fHeader n)) src #[] 0 (fLine n) (fuel+1) (i+1) out =
    if (fHeader n).closes ⟨src[i+1]!, 0⟩ then (out, i+2)
    else literalBody (.fence (fHeader n)) src #[] 0 (fLine n) fuel (i+2)
      (out.push (String.mk src[i+1]! ++ "\n")) := by
  let l := Line.mk src[i+1]! 0
  have h : (derive literalRules (.fence (fHeader n), l)).getD .stop =
      if (fHeader n).closes l then .close else .keep (String.mk l.chars) := by
    have s : l.strip 0 = l := by
      unfold l
      cases src[i+1]! <;> simp [Line.strip, stripColumns]
    simp only [literalRules, derive, rule, List.findSome?_cons, fHeader]
    rw [s]
    by_cases hc : (Fence.mk '~' n 0 (unescape "".trim)).closes l = true <;> simp [hc]
  rw [literalBody]
  change (match (derive literalRules (.fence (fHeader n), l)).getD .stop with
    | .stop => (out, i+1)
    | .close => (out, i+2)
    | .last s => (out.push (s ++ "\n"), i+2)
    | .keep s => literalBody _ src #[] 0 (fLine n) fuel (i+2) (out.push (s ++ "\n"))) = _
  rw [h]
  change _ = if (fHeader n).closes l then _ else _
  cases e : (fHeader n).closes l <;> rfl

/-- The three possible continuations in the actual block grammar. -/
def fBody (n m k : Nat) : String :=
  if n ≤ m then ""
  else if n ≤ k then payload m
  else payload m ++ payload k ++ "x\n"

theorem literal_content (n m k : Nat) (h : 3 ≤ n) :
    (literal (.fence (fHeader n)) (fSource n m k) #[] 0 (fLine n)).1 =
      .code (fHeader n).info (fBody n m k) := by
  let B := literalBody (.fence (fHeader n)) (fSource n m k) #[] 0 (fLine n)
  change Block.code (fHeader n).info (String.join (B 3 1 #[]).1.toList) = _
  have e₁ : (fHeader n).closes ⟨(fSource n m k)[1]!, 0⟩ = decide (n ≤ m) := fence_closes n m
  have e₂ : (fHeader n).closes ⟨(fSource n m k)[2]!, 0⟩ = decide (n ≤ k) := fence_closes n k
  have e₃ : (fHeader n).closes ⟨(fSource n m k)[3]!, 0⟩ = false := by
    change (decide (n ≤ 0) && _) = false
    simp [show ¬ n ≤ 0 by omega]
  unfold B
  rw [literal_step n _ 2 0, literal_step n _ 1 1, literal_step n _ 0 2]
  simp only [e₁, e₂, e₃, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  by_cases u : n ≤ m
  · simp [u, fBody, String.join]
  · by_cases v : n ≤ k
    · simp [u, v, fBody, payload, fSource, String.join] <;> rfl
    · simp [u, v, fBody, payload, fSource, String.join, literalBody] <;> rfl

end CM
