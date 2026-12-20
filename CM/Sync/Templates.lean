import CM.Surface.Tokens
import CM.MultiFSM
import CM.Ext.Probe
import CM.Ext.Refs

/-!
# Regular domains of the paragraph and fence observations

The tests identify the source templates only. They impose no restriction
on opcode execution or on the relative lengths of fence rows.
-/
namespace CM.Sync.Templates
open Surface.Machine

namespace Paragraph

/-- Reading right to left, `ready` sees a full program. Each operation
extends it by one of the seven spellings, then another escape. -/
inductive State where
  | eof | gap | dot | ready | afterA | star | under | close | p | paren | dead
  deriving DecidableEq

open State

def step (c : Char) : State → State
  | eof => if c = 'z' then gap else dead
  | gap => if c = '.' then dot else dead
  | dot => if c = '\\' then ready else dead
  | ready =>
    if c = '[' then gap else if c = ']' then gap else
    if c = 'a' then afterA else if c = '*' then star else
    if c = '_' then under else if c = ')' then close else dead
  | afterA => if c = '*' then gap else if c = '_' then gap else dead
  | star | under => if c = 'a' then gap else dead
  | close => if c = 'p' then p else dead
  | p => if c = '(' then paren else dead
  | paren => if c = ']' then gap else dead
  | dead => dead

def machine : IG.Look.DFA State Char :=
  ⟨[eof,gap,dot,ready,afterA,star,under,close,p,paren,dead],
    by intro q; cases q <;> decide, step, eof⟩

private def Describes : State → Chars → Prop
  | eof, xs => xs = []
  | gap, xs => ∃ w : List Op, xs = w.flatMap token ++ ['z']
  | dot, xs => ∃ w : List Op, xs = '.' :: (w.flatMap token ++ ['z'])
  | ready, xs => ∃ w, xs = program w
  | afterA, xs => ∃ w, xs = 'a' :: program w
  | star, xs => ∃ w, xs = '*' :: program w
  | under, xs => ∃ w, xs = '_' :: program w
  | close, xs => ∃ w, xs = ')' :: program w
  | p, xs => ∃ w, xs = 'p' :: ')' :: program w
  | paren, xs => ∃ w, xs = '(' :: 'p' :: ')' :: program w
  | dead, _ => True

private theorem preserves (q : State) (c : Char) (xs : Chars) (h : Describes q xs) :
    Describes (step c q) (c :: xs) := by
  cases q with
  | dead => exact True.intro
  | eof =>
    change xs = [] at h
    subst xs
    simp only [step]
    split
    · subst c; exact ⟨[],rfl⟩
    · exact True.intro
  | ready =>
    obtain ⟨w,rfl⟩ := h
    simp only [step]
    repeat' split
    · subst c; exact ⟨.inc :: w,rfl⟩
    · subst c; exact ⟨.dec :: w,rfl⟩
    all_goals first | subst c; exact ⟨w,rfl⟩ | exact True.intro
  | afterA =>
    obtain ⟨w,rfl⟩ := h
    simp only [step]
    repeat' split
    · subst c; exact ⟨.push false :: w,rfl⟩
    · subst c; exact ⟨.push true :: w,rfl⟩
    · exact True.intro
  | star | under | paren =>
    obtain ⟨w,rfl⟩ := h
    simp only [step]
    split
    · subst c
      first | exact ⟨.pop false :: w,rfl⟩
            | exact ⟨.pop true :: w,rfl⟩
            | exact ⟨.zero :: w,rfl⟩
    · exact True.intro
  | gap | dot | close | p =>
    obtain ⟨w,rfl⟩ := h
    simp only [step]
    split
    · subst c; exact ⟨w,rfl⟩
    · exact True.intro

theorem sound (xs : Chars) (h : machine.run xs = ready) : ∃ w, xs = program w := by
  have describes (ys : Chars) : Describes (machine.run ys) ys := by
    induction ys with
    | nil => exact Eq.refl []
    | cons c ys ih => exact preserves _ c ys ih
  have ok := describes xs
  rw [h] at ok
  exact ok

theorem complete (w : List Op) : machine.run (program w) = ready := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    let pre := ['\\','.'] ++ (token x).take ((token x).length - 2)
    have spell : program (x :: w) = pre ++ program w := by
      cases x with
      | push b | pop b => cases b <;> rfl
      | _ => rfl
    rw [spell]
    change (pre ++ program w).foldr machine.step machine.eof = _
    rw [List.foldr_append]
    change pre.foldr machine.step (machine.run (program w)) = _
    rw [ih]
    unfold pre
    cases x with
    | push b | pop b => cases b <;> rfl
    | _ => rfl

end Paragraph

def isProgram : IG.Probe Char Bool :=
  IG.Probe.dfa Paragraph.machine fun q => decide (q = .ready)

theorem program_iff (xs : Chars) :
    isProgram.run xs = true ↔ ∃ w, xs = program w := by
  change decide (Paragraph.machine.run xs = .ready) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨Paragraph.sound xs,by rintro ⟨w,rfl⟩; exact Paragraph.complete w⟩

open Multi.FSM

private def advance (q : State) (c : Char) := (counter.step q c).1

/-- The executable scan uses just the control state of the fence counter.
The finite set of acceptance predicates occurs only in the proof. -/
def isFence : IG.Probe Char Bool :=
  ⟨fun xs => decide (xs.foldl advance .start = .done), by
    let m : IG.Look.DFA (State → Bool) Char :=
      ⟨ExtRefs.functions [false,true] false counter.states,
       ExtRefs.functions_all _ (by intro b; cases b <;> simp) _ _ counter.all,
       fun c f q => f (advance q c), fun q => decide (q = .done)⟩
    have eq (xs : Chars) (q : State) :
        m.run xs q = decide (xs.foldl advance q = .done) := by
      induction xs generalizing q with
      | nil => rfl
      | cons c xs ih => exact ih (advance q c)
    exact ⟨_,m,fun f => f .start,fun xs => eq xs .start⟩⟩

theorem fence_iff (xs : Chars) :
    isFence.run xs = true ↔ ∃ n ms, xs = Multi.source n ms ∧ 3 ≤ n := by
  have proj (ys : Chars) (q : State) :
      ys.foldl advance q = (counter.run q ys).1 := by
    induction ys generalizing q with
    | nil => rfl
    | cons c ys ih => exact ih (advance q c)
  change decide (xs.foldl advance .start = .done) = true ↔ _
  rw [decide_eq_true_eq,proj]
  constructor
  · intro h
    have eq : counter.run .start xs = (.done,(counter.run .start xs).2) :=
      Prod.ext h rfl
    obtain ⟨n,ms,e,hn,_⟩ := (run_iff xs _ _).mp eq
    exact ⟨n,ms,e,hn⟩
  · rintro ⟨n,ms,rfl,hn⟩
    rw [run_source _ _ hn]

end CM.Sync.Templates
