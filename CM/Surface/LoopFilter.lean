import CM.Surface.Protocol
import CM.Ext.Language

/-!
# A regular restriction to the transfer protocol

The automaton checks the opcode pattern only. In particular it cannot
test the number of rounds, compare transfer widths, or check the counter.
An increment may belong to an initial pair or to a returning pair.
Reading backwards, the next opcode resolves this only ambiguity.
-/
namespace CM.Surface.Machine
namespace Protocol

inductive Q where
  | ready | pending | starts | pendingStart | backs | pendingBack
  | moves | pendingMove | dead
  deriving DecidableEq, Repr
open Q

def delta : Op → Q → Q
  | .inc, .ready => pending
  | .inc, .starts => pendingStart
  | .inc, .backs => pendingBack
  | .push false, .pending | .push false, .pendingStart => starts
  | .pop true, .pending | .pop true, .pendingBack => backs
  | .zero, .ready | .zero, .backs => moves
  | .push true, .moves => pendingMove
  | .dec, .pendingMove => moves
  | .pop false, .moves => ready
  | _, _ => dead

def machine : IG.Look.DFA Q Op :=
  ⟨[ready,pending,starts,pendingStart,backs,pendingBack,moves,pendingMove,dead],
    by intro q; cases q <;> decide,delta,ready⟩

def accept : Q → Bool
  | .ready | .starts => true
  | _ => false

private def initPairs (n : Nat) := (List.replicate n start).flatten
private def moving (k : Nat) := (List.replicate k ([.dec,.push true] : List Op)).flatten
private def returning (l : Nat) := (List.replicate l ([.pop true,.inc] : List Op)).flatten
private def steps (ps : List (Nat × Nat)) := ps.flatMap (fun p => step p.1 p.2)

private theorem init_eq (n : Nat) (w : List Op) :
    initPairs (n+1) ++ w = .push false :: .inc :: (initPairs n ++ w) := by
  rw [initPairs,List.replicate_succ]
  rfl

private theorem moving_eq (k : Nat) (w : List Op) :
    moving (k+1) ++ w = .dec :: .push true :: (moving k ++ w) := by
  rw [moving,List.replicate_succ]
  rfl

private theorem returning_eq (l : Nat) (w : List Op) :
    returning (l+1) ++ w = .pop true :: .inc :: (returning l ++ w) := by
  rw [returning,List.replicate_succ]
  rfl

private theorem rounds_eq (k l : Nat) (ps : List (Nat × Nat)) :
    steps ((k,l)::ps) =
      .pop false :: (moving k ++ .zero :: (returning l ++ steps ps)) := by
  simp [steps,step,moving,returning]

private def Describes : Q → List Op → Prop
  | .ready, w => ∃ ps, w = steps ps
  | .pending, w => ∃ ps, w = .inc :: steps ps
  | .starts, w => ∃ n ps, w = initPairs n ++ steps ps
  | .pendingStart, w => ∃ n ps, w = .inc :: (initPairs n ++ steps ps)
  | .backs, w => ∃ l ps, w = returning l ++ steps ps
  | .pendingBack, w => ∃ l ps, w = .inc :: (returning l ++ steps ps)
  | .moves, w => ∃ k l ps, w = moving k ++ .zero :: (returning l ++ steps ps)
  | .pendingMove, w => ∃ k l ps, w = .push true :: (moving k ++ .zero :: (returning l ++ steps ps))
  | .dead, _ => True

private theorem preserves (o : Op) (q : Q) (w : List Op) (h : Describes q w) :
    Describes (delta o q) (o :: w) := by
  cases o with
  | push b =>
    cases b <;> cases q <;> try exact True.intro
    · obtain ⟨ps,rfl⟩ := h
      exact ⟨1,ps,rfl⟩
    · obtain ⟨n,ps,rfl⟩ := h
      exact ⟨n+1,ps,(init_eq n _).symm⟩
    · obtain ⟨k,l,ps,rfl⟩ := h
      exact ⟨k,l,ps,rfl⟩
  | pop b =>
    cases b <;> cases q <;> try exact True.intro
    · obtain ⟨k,l,ps,rfl⟩ := h
      exact ⟨(k,l) :: ps,(rounds_eq _ _ _).symm⟩
    · obtain ⟨ps,rfl⟩ := h
      exact ⟨1,ps,rfl⟩
    · obtain ⟨l,ps,rfl⟩ := h
      exact ⟨l+1,ps,(returning_eq l _).symm⟩
  | inc =>
    cases q <;> try exact True.intro
    · obtain ⟨ps,rfl⟩ := h
      exact ⟨ps,rfl⟩
    · obtain ⟨n,ps,rfl⟩ := h
      exact ⟨n,ps,rfl⟩
    · obtain ⟨l,ps,rfl⟩ := h
      exact ⟨l,ps,rfl⟩
  | dec =>
    cases q <;> try exact True.intro
    obtain ⟨k,l,ps,rfl⟩ := h
    exact ⟨k+1,l,ps,(moving_eq k _).symm⟩
  | zero =>
    cases q <;> try exact True.intro
    · obtain ⟨ps,rfl⟩ := h
      exact ⟨0,0,ps,rfl⟩
    · obtain ⟨l,ps,rfl⟩ := h
      exact ⟨0,l,ps,rfl⟩

private theorem describes (w : List Op) : Describes (machine.run w) w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons o w ih => exact preserves o _ _ ih

private theorem backs_run (l : Nat) (w : List Op) (h : machine.run w = ready) :
    machine.run (returning l ++ w) = ready ∨ machine.run (returning l ++ w) = backs := by
  induction l with
  | zero => exact .inl h
  | succ l ih =>
    right
    rw [returning_eq,IG.Look.DFA.run_cons,IG.Look.DFA.run_cons]
    rcases ih with e|e <;> rw [e] <;> rfl

private theorem moving_run (k : Nat) (w : List Op) (h : machine.run w = moves) :
    machine.run (moving k ++ w) = moves := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [moving_eq,IG.Look.DFA.run_cons,IG.Look.DFA.run_cons,ih]
    rfl

private theorem steps_run (ps : List (Nat × Nat)) :
    machine.run (steps ps) = ready := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,l⟩ := p
    have h : machine.run (.zero :: (returning l ++ steps ps)) = moves := by
      rw [IG.Look.DFA.run_cons]
      rcases backs_run l _ ih with e|e <;> rw [e] <;> rfl
    rw [rounds_eq,IG.Look.DFA.run_cons,moving_run _ _ h]
    rfl

private theorem init_run (n : Nat) (w : List Op) (h : machine.run w = ready) :
    machine.run (initPairs n ++ w) = ready ∨ machine.run (initPairs n ++ w) = starts := by
  induction n with
  | zero => exact .inl h
  | succ n ih =>
    right
    rw [init_eq,IG.Look.DFA.run_cons,IG.Look.DFA.run_cons]
    rcases ih with e|e <;> rw [e] <;> rfl

theorem accept_iff (w : List Op) :
    accept (machine.run w) = true ↔ ∃ n ps, w = loop n ps := by
  constructor
  · intro ok
    have h := describes w
    generalize machine.run w = q at ok h
    cases q <;> try contradiction
    · obtain ⟨ps,rfl⟩ := h
      exact ⟨0,ps,rfl⟩
    · exact h
  · rintro ⟨n,ps,rfl⟩
    change accept (machine.run (initPairs n ++ steps ps)) = true
    rcases init_run n _ (steps_run ps) with h|h <;> rw [h] <;> rfl

end Protocol

theorem indexed_loops (h : IG.Indexed Valid) :
    IG.Indexed (fun w => Valid w ∧ ∃ n ps, w = loop n ps) := by
  obtain ⟨N,F,g,hg⟩ := h
  refine ⟨_,_,IG.Look.intersect g Protocol.machine Protocol.accept,fun w => ?_⟩
  rw [IG.Look.intersect_iff,hg,Protocol.accept_iff]

end CM.Surface.Machine
