import CM.Fence
import CM.Sync.Document
import CM.Ext.Probe

/-!
# Regular tests for a two-line fence

Two independent right-to-left scans recognize the template and check the
role on every scalar. Neither automaton compares the widths. The comparison
belongs to the grammar selecting which role the second line should have.
-/
namespace CM.Sync.Choices

def pair (xs : Chars) : Prop :=
  ∃ n m : Nat, 3 ≤ n ∧ 0 < m ∧ xs = ticks n ++ ['\n'] ++ ticks m

theorem widths {n m a b : Nat}
    (h : ticks n ++ ['\n'] ++ ticks m = ticks a ++ ['\n'] ++ ticks b) :
    n = a ∧ m = b := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero => exact ⟨rfl,by simpa [ticks] using congrArg List.length h⟩
    | succ a => simp [ticks,List.replicate_succ] at h
  | succ n ih =>
    cases a with
    | zero => simp [ticks,List.replicate_succ] at h
    | succ a =>
      obtain ⟨e,f⟩ := ih (a := a) (List.cons.inj h).2
      exact ⟨congrArg Nat.succ e,f⟩

namespace Shape

inductive State
  | eof | tail | zero | one | two | many | dead
  deriving DecidableEq, Repr

open State

def step (c : Char) : State → State
  | eof => if c = '~' then tail else dead
  | tail => if c = '~' then tail else if c = '\n' then zero else dead
  | zero => if c = '~' then one else dead
  | one => if c = '~' then two else dead
  | two | many => if c = '~' then many else dead
  | dead => dead

def machine : IG.Look.DFA State Char :=
  ⟨[eof,tail,zero,one,two,many,dead],by intro q; cases q <;> decide,step,eof⟩

private def shape : State → Chars → Prop
  | eof, xs => xs = []
  | tail, xs => ∃ m, 0 < m ∧ xs = ticks m
  | zero, xs => ∃ m, 0 < m ∧ xs = '\n' :: ticks m
  | one, xs => ∃ m, 0 < m ∧ xs = '~' :: '\n' :: ticks m
  | two, xs => ∃ m, 0 < m ∧ xs = '~' :: '~' :: '\n' :: ticks m
  | many, xs => pair xs
  | dead, _ => True

private theorem preserves (c : Char) (xs : Chars) (q : State) (h : shape q xs) :
    shape (step c q) (c::xs) := by
  cases q with
  | dead => trivial
  | eof =>
    have : xs = [] := h
    subst xs
    simp only [step]
    split
    · subst c; exact ⟨1,by decide,rfl⟩
    · trivial
  | tail =>
    obtain ⟨m,hm,rfl⟩ := h
    simp only [step]
    repeat' split
    · subst c; exact ⟨m+1,by omega,rfl⟩
    · subst c; exact ⟨m,hm,rfl⟩
    · trivial
  | zero | one =>
    obtain ⟨m,hm,rfl⟩ := h
    simp only [step]
    split
    · subst c; exact ⟨m,hm,rfl⟩
    · trivial
  | two =>
    obtain ⟨m,hm,rfl⟩ := h
    simp only [step]
    split
    · subst c; exact ⟨3,m,by decide,hm,rfl⟩
    · trivial
  | many =>
    obtain ⟨n,m,hn,hm,rfl⟩ := h
    simp only [step]
    split
    · subst c; exact ⟨n+1,m,by omega,hm,rfl⟩
    · trivial

theorem iff_pair (xs : Chars) : machine.run xs = many ↔ pair xs := by
  constructor
  · have inv : shape (machine.run xs) xs := by
      induction xs with
      | nil => exact Eq.refl []
      | cons c xs ih => exact preserves c xs _ ih
    intro h
    rw [h] at inv
    exact inv
  · rintro ⟨n,m,hn,hm,rfl⟩
    have end_run : machine.run (ticks m) = tail := by
      cases m with
      | zero => contradiction
      | succ m =>
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [show ticks (m+1+1) = '~' :: ticks (m+1) from rfl,IG.Look.DFA.run_cons,ih (by omega)]
          rfl
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 3 i]
    induction i with
    | zero =>
      change machine.run ('~' :: '~' :: '~' :: '\n' :: ticks m) = many
      simp only [IG.Look.DFA.run_cons,end_run]
      rfl
    | succ i ih =>
      change machine.run ('~' :: (ticks (i+3) ++ ['\n'] ++ ticks m)) = many
      rw [IG.Look.DFA.run_cons,ih (by omega)]
      rfl

end Shape

def pairTest : IG.Probe Char Bool :=
  IG.Probe.dfa Shape.machine fun q => decide (q = .many)

theorem pair_iff (xs : Chars) : pairTest.run xs = true ↔ pair xs := by
  change decide (Shape.machine.run xs = .many) = true ↔ _
  rw [decide_eq_true_eq,Shape.iff_pair]

/-- Two bits remember whether LF has been seen and whether all roles in
the suffix agree with the current choice for the second line. -/
private def roleStep (r : Role) (a : Letter) (s : Bool × Bool) : Bool × Bool :=
  let sep := a.1 == '\n'
  let expected := if sep then Role.codeBlock else if s.1 then Role.fenceOpen else r
  (sep || s.1, a.2.1 == expected && s.2)

private def roleMachine (r : Role) : IG.Look.DFA (Bool × Bool) Letter :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],
   by rintro ⟨_|_,_|_⟩ <;> decide,roleStep r,(false,true)⟩

def roleTest (r : Role) : IG.Probe Letter Bool :=
  IG.Probe.dfa (roleMachine r) Prod.snd

private theorem role_cons (r : Role) (a : Letter) (w : Word) :
    (roleMachine r).run (a :: w) = roleStep r a ((roleMachine r).run w) := rfl

private theorem tail_roles (w : Word) (m : Nat) (r : Role) (h : source w = ticks m) :
    ((roleMachine r).run w).1 = false ∧
    (((roleMachine r).run w).2 = true ↔ tags w = List.replicate m r) := by
  induction m generalizing w with
  | zero =>
    have : w = [] := by simpa [source,ticks] using h
    subst w
    exact ⟨rfl,iff_of_true rfl rfl⟩
  | succ m ih =>
    cases w with
    | nil => contradiction
    | cons a w =>
      obtain ⟨hc,hw⟩ := List.cons.inj h
      obtain ⟨line,ok⟩ := ih w hw
      rw [role_cons,List.replicate_succ]
      change a.1 = '~' at hc
      simp only [roleStep,hc,line,Bool.and_eq_true,beq_iff_eq,ok]
      simp [tags]

private theorem lines (w : Word) (n m : Nat) (r : Role)
    (h : source w = ticks n ++ ['\n'] ++ ticks m) :
    ((roleMachine r).run w).1 = true ∧
    (((roleMachine r).run w).2 = true ↔
      tags w = List.replicate n Role.fenceOpen ++ [.codeBlock] ++ List.replicate m r) := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons a w =>
      obtain ⟨hc,hw⟩ := List.cons.inj h
      obtain ⟨line,ok⟩ := tail_roles w m r hw
      rw [role_cons]
      change a.1 = '\n' at hc
      simp only [roleStep,hc,line,Bool.and_eq_true,beq_iff_eq,ok]
      simp [tags]
  | succ n ih =>
    cases w with
    | nil => contradiction
    | cons a w =>
      obtain ⟨hc,hw⟩ := List.cons.inj h
      obtain ⟨line,ok⟩ := ih w hw
      rw [role_cons,List.replicate_succ]
      change a.1 = '~' at hc
      simp only [roleStep,hc,line,Bool.and_eq_true,beq_iff_eq,ok]
      simp [tags]

theorem role_iff (w : Word) (n m : Nat) (r : Role)
    (h : source w = ticks n ++ ['\n'] ++ ticks m) :
    (roleTest r).run w = true ↔
      tags w = List.replicate n Role.fenceOpen ++ [.codeBlock] ++ List.replicate m r :=
  (lines w n m r h).2

end CM.Sync.Choices
