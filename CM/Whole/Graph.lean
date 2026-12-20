import CM.Whole.Code
import CM.Whole.Lower
import CM.Whole.Lossless

/-!
# The full graph of source and resolved syntax is not multiple context-free

The automaton here reads the serialization, not the source grammar. It
answers one regular tree query by inspecting the first two string fields
of a leading code block. All other information can be erased.
-/
namespace CM.Whole
open Event

def language : Word → Prop := Lower.Graph encode

theorem language_iff (v : Word) :
    language v ↔ ∃ xs d, Parses (String.mk xs) d ∧ v = encode xs d := by
  simp [language,Lower.Graph,parses_iff]

theorem encoded_iff (xs : Chars) (d : Document) :
    language (encode xs d) ↔ Parses (String.mk xs) d := by
  rw [parses_iff]
  constructor
  · rintro ⟨ys,h⟩
    obtain ⟨rfl,e⟩ := encode_inj h
    exact e.symm
  · intro h
    exact ⟨xs,by rw [h]⟩

theorem total_unique (xs : Chars) : ∃ d, language (encode xs d) ∧ ∀ e, language (encode xs e) → e = d := by
  simp only [encoded_iff,parses_iff]
  exact ⟨_,rfl,fun _ h => h.symm⟩

namespace Fence
inductive Q where
  | start | first | kind | info | body | yes | no
  deriving DecidableEq, Repr
open Q

def step : Q → Event → Q
  | start, .tag .doc => first
  | first, .tag .tree => kind
  | kind, .tag .code => info
  | info, .glyph _ => info
  | info, .tag .stop => body
  | body, .glyph c => if c = 'x' then yes else body
  | yes, _ => yes
  | _, _ => no

def observe : Lower.Observer Sym Q where
  states := [start, first, kind, info, body, yes, no]
  all := by intro q; cases q <;> simp
  start := start
  step q t := Sum.elim (fun _ => q) (step q) t
  accept q := q = yes

private theorem skip (xs : Chars) (q : Q) :
    (xs.map Sum.inl).foldl observe.step q = q := by
  induction xs with
  | nil => rfl
  | cons c xs ih => exact ih

private theorem fixed (w : Tape) (q : Q) (hq : q = yes ∨ q = no) :
    w.foldl step q = q := by
  induction w with
  | nil => rfl
  | cons t w ih => rcases hq with rfl|rfl <;> exact ih

private theorem info_end (i : Chars) :
    ((i.map glyph ++ [tag .stop]).foldl step info) = body := by
  induction i with
  | nil => rfl
  | cons c cs ih => exact ih

private theorem body_end (s : Chars) (tail : Tape) :
    ((s.map glyph ++ [tag .stop]) ++ tail).foldl step body = yes ↔ 'x' ∈ s := by
  induction s with
  | nil =>
    change tail.foldl step no = yes ↔ _
    rw [fixed _ _ (Or.inr rfl)]; simp
  | cons c s ih =>
    change ((s.map glyph ++ [tag .stop]) ++ tail).foldl step
      (if c = 'x' then yes else body) = yes ↔ _
    by_cases h : c = 'x'
    · rw [if_pos h,fixed _ _ (Or.inl rfl)]; simp [h]
    · rw [if_neg h,ih]; simp [Ne.symm h]

theorem exact_query (xs : Chars) (d : Document) :
    observe.accept (observe.run (encode xs d)) ↔ Multi.seesX d := by
  rw [Lower.Observer.run,encode,List.foldl_append,skip,List.foldl_map]
  change (blocks d).foldl step first = yes ↔ _
  cases d with
  | nil => change no = yes ↔ False; simp
  | cons t ts =>
    change (block t ++ blocks ts).foldl step kind = yes ↔ _
    cases t with
    | code i s =>
      change ((string i ++ string s) ++ blocks ts).foldl step info = yes ↔ 'x' ∈ s.toList
      rw [List.append_assoc,List.foldl_append, string,info_end]
      exact body_end s.toList _
    | _ =>
      simp only [block,List.cons_append,List.foldl_cons,step]
      rw [fixed _ _ (Or.inr rfl)]
      simp [Multi.seesX]
end Fence

theorem not_mcfl : ¬ Lower.MCFL language :=
  Lower.graph_not_mcfl encode Fence.observe sourceLetter project Fence.exact_query

theorem not_conventional : ¬ Lower.Conventional language :=
  fun h => not_mcfl h.mcfl

end CM.Whole
