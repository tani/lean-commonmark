import CM.ConjunctiveSurface
import CM.ConjunctiveCode
import CM.ConjunctiveTracks

namespace CM.CIG.Paragraph
open Surface Machine

private def spelling : Op → Chars
  | .push false => ['*','a','\\','.']
  | .push true => ['_','a','\\','.']
  | .pop false => ['a','*','\\','.']
  | .pop true => ['a','_','\\','.']
  | .inc => ['[','\\','.']
  | .dec => [']','\\','.']
  | .zero => [']','(','p',')','\\','.']

private theorem spelling_eq : token = spelling := by
  funext x; cases x <;> first | rfl | (rename_i b; cases b <;> rfl)

private theorem unique_head (a b : Op) (u v : Chars)
    (h : token a ++ u = token b ++ v) : a = b ∧ u = v := by
  rw [spelling_eq] at h
  cases a <;> cases b
  all_goals repeat' (rename_i z; cases z)
  all_goals simp (config := {decide := true}) [spelling] at h ⊢ <;> assumption

private theorem ne_nil (a : Op) (u : Chars) : token a ++ u ≠ [] := by
  rw [spelling_eq]
  cases a <;> first | (solve | simp [spelling]) | (rename_i b; cases b <;> simp [spelling])

theorem injective (u v : List Op) (h : u.flatMap token = v.flatMap token) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a t => exact absurd h.symm (ne_nil a _)
  | cons a t ih =>
    cases v with
    | nil => exact absurd h (ne_nil a _)
    | cons b s =>
      rw [List.flatMap_cons,List.flatMap_cons] at h
      obtain ⟨rfl,e⟩ := unique_head _ _ _ _ h
      rw [ih s e]

def markdown := Code.compile grammar token ['\\','.'] ['z']

theorem raw_iff (s : Chars) :
    markdown.Generates s ↔ ∃ w, Valid w ∧ s = program w := by
  rw [markdown,Code.compile_iff _ _ _ _ injective]
  simp only [generates_iff,program]

theorem program_iff (w : List Op) : markdown.Generates (program w) ↔ Valid w := by
  rw [raw_iff]
  constructor
  · rintro ⟨u,hu,e⟩
    simp only [program,List.append_cancel_right_eq,List.append_cancel_left_eq] at e
    rw [injective _ _ e]; exact hu
  · exact fun h => ⟨w,h,rfl⟩

def family (xs : Chars) := ∃ w, xs = program w

theorem markdown_iff (xs : Chars) :
    markdown.Generates xs ↔ family xs ∧ plain (CM.parse (String.mk xs)) = true := by
  constructor
  · intro h
    obtain ⟨w,v,rfl⟩ := (raw_iff xs).mp h
    exact ⟨⟨w,rfl⟩,(plain_iff _).mpr v⟩
  · rintro ⟨⟨w,rfl⟩,h⟩
    exact (program_iff w).mpr ((plain_iff w).mp h)

theorem source_separation :
    Conjunctive markdown.Generates ∧ ¬ IG.Indexed markdown.Generates :=
  ⟨⟨_,_,markdown,fun _ => Iff.rfl⟩,source_not_indexed program_iff⟩

end CM.CIG.Paragraph
