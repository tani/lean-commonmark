import CM.Surface.Tokens
import CM.Ext.Language
import CM.Whole.Filter

/-!
# Inverse images of non-erasing encodings

Mark just the first letter of each chunk with its generator. A reverse
automaton stores an unfinished suffix of a chunk. It validates that the
unmarked letters following each mark are exactly the required ones.
After filtering, the marks alone spell the inverse word. No unique
decodability assumption on the encoding is needed.
-/
namespace CM.IG.Inverse
open PEG.Finite

variable {A B : Type}

def chunks (a : Domain A) (b : Domain B) : Domain (A ⊕ B) :=
  ⟨a.values.map Sum.inl ++ b.values.map Sum.inr,by
    intro x; cases x <;> simp [a.all,b.all]⟩

private def suffixes : List A → List (List A)
  | [] => [[]]
  | c :: cs => (c :: cs) :: suffixes cs

private theorem self_mem (xs : List A) : xs ∈ suffixes xs := by
  cases xs <;> exact List.mem_cons_self

private theorem tail_mem {x : A} {xs : List A} (ts : List A)
    (h : x :: xs ∈ suffixes ts) : xs ∈ suffixes ts := by
  induction ts with
  | nil => simp [suffixes] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e | h
    · cases e; exact List.mem_cons_of_mem _ (self_mem _)
    · exact List.mem_cons_of_mem _ (ih h)

variable (b : Domain B) (f : B → List A)

private def tails := [] :: b.values.flatMap fun x => suffixes (f x).tail

private theorem closed {c : A} {xs : List A} (h : c :: xs ∈ tails b f) :
    xs ∈ tails b f := by
  rcases List.mem_cons.mp h with no | h
  · contradiction
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp h
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hx,tail_mem _ e⟩)

private abbrev Part := {xs // xs ∈ tails b f}
private def boundary : Part b f := ⟨[],List.mem_cons_self⟩
private def parts : Domain (Part b f) := ⟨(tails b f).attach,List.mem_attach _⟩
private def flag (x : B) : List (A ⊕ B) := .inr x :: (f x).tail.map Sum.inl

variable [DecidableEq A]

private def step : A ⊕ B → Option (Part b f) → Option (Part b f)
  | _,none => none
  | .inl c,some t => if h : c :: t.val ∈ tails b f then some ⟨_,h⟩ else none
  | .inr x,some t => if t.val = (f x).tail then some (boundary b f) else none

private def dfa : Look.DFA (Option (Part b f)) (A ⊕ B) :=
  ⟨(parts b f).opt.values,(parts b f).opt.all,step b f,some (boundary b f)⟩

private theorem incomplete {u : List (A ⊕ B)}
    (ok : (dfa b f).run u = some (boundary b f))
    (xs : List A) (h : xs ∈ tails b f) :
    (dfa b f).run (xs.map Sum.inl ++ u) = some ⟨xs,h⟩ := by
  induction xs with
  | nil => exact ok
  | cons c xs ih =>
    rw [List.map_cons,List.cons_append,Look.DFA.run_cons,ih (closed b f h)]
    exact dif_pos h

private theorem complete (xs : List B) :
    (dfa b f).run (xs.flatMap (flag f)) = some (boundary b f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have mem : (f x).tail ∈ tails b f :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,b.all x,self_mem _⟩)
    rw [List.flatMap_cons,flag,List.cons_append,Look.DFA.run_cons,
      incomplete b f ih _ mem]
    exact if_pos rfl

private theorem sound {u : List (A ⊕ B)} {p : Part b f}
    (ok : (dfa b f).run u = some p) :
    ∃ xs : List B, u = p.val.map Sum.inl ++ xs.flatMap (flag f) := by
  induction u generalizing p with
  | nil =>
    change some (boundary b f) = some p at ok
    cases ok; exact ⟨[],rfl⟩
  | cons a u ih =>
    rw [Look.DFA.run_cons] at ok
    cases e : (dfa b f).run u with
    | none => rw [e] at ok; cases a <;> contradiction
    | some q =>
      obtain ⟨xs,h⟩ := ih e
      rw [e] at ok
      change step b f a (some q) = some p at ok
      cases a with
      | inl c =>
        rw [step] at ok
        split at ok
        · cases ok; exact ⟨xs, by rw [h];rfl⟩
        · contradiction
      | inr x =>
        rw [step] at ok
        split at ok
        · rename_i eq
          cases ok
          exact ⟨x :: xs, by rw [h,eq];rfl⟩
        · contradiction

private def marks : Probe (A ⊕ B) Bool :=
  Probe.dfa (dfa b f) fun p => decide (p = some (boundary b f))

private theorem marks_iff (u : List (A ⊕ B)) :
    (marks b f).run u = true ↔ ∃ xs : List B, u = xs.flatMap (flag f) := by
  change decide ((dfa b f).run u = some (boundary b f)) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro h; exact sound b f h
  · rintro ⟨xs,rfl⟩; exact complete b f xs

private def letter (ne : ∀ x, f x ≠ []) : A ⊕ B → A
  | .inl c => c
  | .inr x => (f x).head (ne x)

omit [DecidableEq A] in
private theorem decode (ne : ∀ x, f x ≠ []) (xs : List B) :
    (xs.flatMap (flag f)).map (letter f ne) = xs.flatMap f := by
  have one (x : B) : (flag f x).map (letter f ne) = f x := by
    simp only [flag,List.map_cons,List.map_map]
    change (f x).head (ne x) :: (f x).tail.map id = f x
    rw [List.map_id]
    have aux : ∀ (ys : List A) (h : ys ≠ []), ys.head h :: ys.tail = ys := by
      intro ys h; cases ys with
      | nil => contradiction
      | cons => rfl
    exact aux _ _
  simp only [List.map_flatMap,one]

private def keep : A ⊕ B → List B
  | .inl _ => []
  | .inr x => [x]

omit [DecidableEq A] in
private theorem project (xs : List B) : (xs.flatMap (flag f)).flatMap keep = xs := by
  have only (cs : List A) :
      (cs.map (Sum.inl : A → A ⊕ B)).flatMap keep = [] := by
    induction cs <;> simp_all [keep]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_append,ih,flag,List.flatMap_cons,only];rfl

theorem _root_.CM.IG.Indexed.preimage_nonempty {L : Lang A} (h : Indexed L)
    (a : Domain A) (b : Domain B) (f : B → List A) (ne : ∀ x, f x ≠ []) :
    Indexed (fun w => L (w.flatMap f)) := by
  classical
  have tagged := (h.preimage (chunks a b) (letter f ne)).filter (marks b f)
  obtain ⟨N,F,g,hg⟩ := tagged.emit keep
  refine ⟨N,F,g,fun w => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨u,⟨hu,ok⟩,rfl⟩
    obtain ⟨xs,rfl⟩ := (marks_iff b f u).mp ok
    rw [project]; rwa [decode] at hu
  · intro hw
    exact ⟨_,⟨by rw [decode];exact hw,(marks_iff b f _).mpr ⟨w,rfl⟩⟩,project f w⟩

end CM.IG.Inverse

namespace CM.Surface.Machine
open IG IG.Probe

inductive Chunk where
  | start | stop | letter (x : Op)
  deriving DecidableEq
open Chunk

private def inventory : PEG.Finite.Domain Chunk :=
  ⟨[start, stop, letter .inc, letter .dec, letter .zero,
    letter (.push true), letter (.push false), letter (.pop true), letter (.pop false)], by
    intro c
    cases c with
    | letter x => cases x <;> first | decide | rename_i b; cases b <;> decide
    | _ => decide⟩

private def spelling : Chunk → Chars
  | .start => ['\\','.']
  | .stop => ['z']
  | .letter x => token x

private theorem nonempty (c : Chunk) : spelling c ≠ [] := by
  cases c with
  | letter x => cases x <;> first | decide | rename_i b; cases b <;> decide
  | _ => decide

private def op : Chunk → Bool
  | .letter _ => true
  | _ => false

private def filterChunks : Probe Chunk Bool :=
  requirePrefix [start] (skipping op (requirePrefix [stop] done))

private def frame (xs : List Op) := start :: (xs.map letter ++ [stop])

private theorem filter_iff (w : List Chunk) :
    filterChunks.run w = true ↔ ∃ xs : List Op, w = frame xs := by
  have skip (ts : List Chunk) :
      ts.dropWhile op = [stop] ↔ ∃ xs : List Op, ts = xs.map letter ++ [stop] := by
    constructor
    · induction ts with
      | nil => simp
      | cons c ts ih =>
        cases c with
        | stop => intro h; exact ⟨[],h⟩
        | start => simp [List.dropWhile_cons,op]
        | letter x =>
          intro h
          obtain ⟨xs,e⟩ := ih h
          exact ⟨x::xs,by rw [e];rfl⟩
    · rintro ⟨xs,rfl⟩
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
  simp only [filterChunks,prefix_iff,skipping,done,List.isEmpty_iff,exists_eq_right,
    List.append_nil,skip]
  constructor
  · rintro ⟨_,rfl,xs,rfl⟩
    exact ⟨xs,rfl⟩
  · rintro ⟨xs,rfl⟩
    exact ⟨_,rfl,xs,rfl⟩

private def collect : Chunk → List Op
  | .letter x => [x]
  | _ => []

private theorem frame_spelling (xs : List Op) : (frame xs).flatMap spelling = program xs := by
  simp only [frame,List.flatMap_cons,List.flatMap_append,List.flatMap_map,spelling,
    List.flatMap_nil,List.append_nil,List.append_assoc,program]

private theorem frame_collect (xs : List Op) : (frame xs).flatMap collect = xs := by
  have e : (xs.map letter).flatMap collect = xs := by
    induction xs <;> simp_all [collect]
  rw [frame,List.flatMap_cons,List.flatMap_append,e]
  simp [collect]

theorem indexed_program {L : Chars → Prop} (h : IG.Indexed L) :
    IG.Indexed (fun w => L (program w)) := by
  have chunks := h.preimage_nonempty ⟨IG.Classes.chars,IG.Classes.mem_chars⟩
    inventory spelling nonempty
  obtain ⟨N,F,g,hg⟩ := (chunks.filter filterChunks).emit collect
  refine ⟨N,F,g,fun w => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨u,⟨hu,ok⟩,rfl⟩
    obtain ⟨xs,rfl⟩ := (filter_iff u).mp ok
    rw [frame_collect]; rwa [frame_spelling] at hu
  · intro hw
    exact ⟨frame w,⟨by rwa [frame_spelling],(filter_iff _).mpr ⟨w,rfl⟩⟩,frame_collect w⟩

end CM.Surface.Machine
