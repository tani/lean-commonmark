import CM.Transducer.Syntax
import CM.Sync.Shape

/-!
# Asynchronous, order-preserving trace transductions

One action reads zero or one scalar and emits a finite word. A grammar
generates complete action sequences. Independent derivations and epsilon
actions are allowed. This is a two-homomorphism model, not a definition
of all possible higher-order or copying tree transducers.
-/
namespace CM.Transducer
open Whole.Lower

structure Ports (A B : Type) where
  input : A → Option Char
  output : A → List B

variable {A B Q : Type}

def Runs (p : Ports A B) (L : IG.Lang A) (xs : Chars) (ys : List B) :=
  ∃ z, L z ∧ z.filterMap p.input = xs ∧ z.flatMap p.output = ys

structure IndexedMachine (N F A B : Type) where
  rules : IG.Grammar N F A
  ports : Ports A B

def IndexedMachine.Translates {N F : Type} (g : IndexedMachine N F A B) :=
  Runs g.ports g.rules.Generates

/-- Pull a finite output observation back along a variable-rate write port. -/
def pull (emit : A → List B) (o : Observer B Q) : Observer A Q :=
  ⟨o.states,o.all,o.start,fun q a => (emit a).foldl o.step q,o.accept⟩

theorem pull_run (emit : A → List B) (o : Observer B Q) (z : List A) :
    (pull emit o).run z = o.run (z.flatMap emit) := by
  have aux (w : List A) (q : Q) :
      w.foldl (pull emit o).step q = (w.flatMap emit).foldl o.step q := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => rw [List.foldl_cons,ih,List.flatMap_cons,List.foldl_append]; rfl
  exact aux z _

def inverse (T : Chars → List B → Prop) (o : Observer B Q) (xs : Chars) :=
  ∃ ys, T xs ys ∧ o.accept (o.run ys)

theorem slice_iff (p : Ports A B) (L : IG.Lang A) (o : Observer B Q) (xs : Chars) :
    (pull p.output o).slice p.input L xs ↔ inverse (Runs p L) o xs := by
  simp only [Observer.slice,pull_run]
  constructor
  · rintro ⟨z,h,a,e⟩
    exact ⟨_,⟨z,h,e,rfl⟩,a⟩
  · rintro ⟨_,⟨z,h,e,rfl⟩,a⟩
    exact ⟨z,h,a,e⟩

theorem inverse_indexed (p : Ports A B) {L : IG.Lang A} (h : IG.Indexed L)
    (o : Observer B Q) : IG.Indexed (inverse (Runs p L) o) := by
  rw [← show (pull p.output o).slice p.input L = inverse (Runs p L) o from
    funext fun xs => propext (slice_iff p L o xs)]
  exact (pull p.output o).indexed p.input h

open Surface
/-- An output-only observation of syntax, without lexical payloads,
reference tape, source offsets, interleaving, or recovery conventions. -/
def StructureOut (xs : Chars) (es : List Edge) :=
  ∃ d, Translate xs d ∧ outline d.trees = es

theorem structure_iff (xs : Chars) (es : List Edge) :
    StructureOut xs es ↔ outline (Surface.parse (String.mk xs)).trees = es := by
  simp [StructureOut,translate_iff]

def allowed : Observer Edge Bool :=
  ⟨[false,true],by intro b; cases b <;> simp,true,fun q e => q && permitted e,(· = true)⟩

theorem allowed_iff (es : List Edge) :
    allowed.accept (allowed.run es) ↔ es.all permitted = true := by
  have aux (w : List Edge) (b : Bool) :
      w.foldl allowed.step b = (b && w.all permitted) := by
    induction w generalizing b with
    | nil => simp
    | cons e w ih => rw [List.foldl_cons,ih]; simp [allowed,Bool.and_assoc]
  rw [Observer.run,aux]; rfl

def singleCode := pull (fun e : Edge => [Sum.inr (Sum.inr e)]) OnlyCode.read

theorem singleCode_iff (es : List Edge) :
    singleCode.accept (singleCode.run es) ↔ es = surround .codeBlock := by
  unfold singleCode
  rw [pull_run]
  change OnlyCode.read.accept _ ↔ _
  rw [OnlyCode.accept_iff]
  have eq : events (es.flatMap (fun e => [Sum.inr (Sum.inr e)])) = es := by
    induction es with
    | nil => rfl
    | cons e es ih => exact congrArg (e :: ·) ih
  rw [eq]

theorem observe_iff (o : Observer Edge Q) (xs : Chars) :
    inverse StructureOut o xs ↔
      o.accept (o.run (outline (Surface.parse (String.mk xs)).trees)) := by
  simp [inverse,structure_iff]

theorem emphasis :
    ¬ IG.Indexed (inverse StructureOut allowed) := by
  apply Machine.source_not_indexed
  intro ops
  rw [observe_iff,allowed_iff,Sync.inspect_program]

theorem fence (n : Nat) (ms : List Nat) (hn : 3 ≤ n) :
    inverse StructureOut singleCode (Multi.source n ms) ↔ ∀ m ∈ ms, m < n := by
  rw [observe_iff,singleCode_iff,OnlyCode.outline_iff,FenceIG.only_code_iff _ _ hn]

/-- Nondeterministic traces are allowed. Even their observable relation
on the structural output alone cannot be exact with IL or MCFL control. -/
theorem separation (p : Ports A Edge) (L : IG.Lang A)
    (eq : Runs p L = StructureOut) : ¬ IG.Indexed L ∧ ¬ MCFL L := by
  constructor
  · intro h
    have r := inverse_indexed p h allowed
    rw [eq] at r
    exact emphasis r
  · apply (pull p.output singleCode).not_mcfl p.input L
    intro n ms hn
    rw [slice_iff,eq,fence n ms hn]

theorem no_indexed {N F : Type} (g : IndexedMachine N F A Edge) :
    g.Translates ≠ StructureOut :=
  fun eq => (separation g.ports g.rules.Generates eq).1 (IG.Indexed.base _)

end CM.Transducer
