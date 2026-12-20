import CM.Surface.OnlyCode
import CM.Surface.FenceIG
import CM.Surface.Annotation

/-!
# The independent non-MCFL lower bound

Inspect only the two tags surrounding a single code block. In the
fence family any premature close leaves a second nonempty block.
No character of the block payload is used by the syntax observer.
-/
namespace CM.Surface
open Whole.Lower

namespace OnlyCode

inductive State where
  | start | body | done | reject
  deriving DecidableEq

open State

def step : State → Edge → State
  | start, (true,.codeBlock) => body
  | body, (false,.codeBlock) => done
  | _, _ => reject

def read : Observer Letter State where
  states := [start,body,done,reject]
  all := by intro q; cases q <;> simp
  start := start
  step q a := match event a with
    | none => q
    | some e => step q e
  accept q := q = done

private theorem fold (w : Word) (q : State) :
    w.foldl read.step q = (events w).foldl step q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons,ih]
    cases h : event a <;> simp [events,read,h]

private theorem reject_all (es : List Edge) : es.foldl step reject = reject := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨_,_⟩
    exact ih

private theorem accepted (es : List Edge) :
    es.foldl step start = done ↔ es = surround .codeBlock := by
  have last (xs : List Edge) : xs.foldl step done = done ↔ xs = [] := by
    cases xs with
    | nil => simp
    | cons a xs => simp [step,reject_all]
  have closed (xs : List Edge) :
      xs.foldl step body = done ↔ xs = [(false,Kind.codeBlock)] := by
    cases xs with
    | nil => simp
    | cons a xs =>
      rcases a with ⟨b,k⟩
      cases b <;> cases k <;> simp [step,last,reject_all]
  cases es with
  | nil => simp [surround]
  | cons a xs =>
    rcases a with ⟨b,k⟩
    cases b <;> cases k <;> simp [step,closed,reject_all,surround]

private theorem empty (ts : List Tree) : outline ts = [] ↔ ts = [] := by
  cases ts with
  | nil => simp [outline]
  | cons t ts =>
    cases t <;> simp [outline,branch,surround]

theorem outline_iff (ts : List Tree) :
    outline ts = surround .codeBlock ↔ ∃ i s, ts = [.code i s] := by
  cases ts with
  | nil => simp [outline,surround]
  | cons t ts =>
    cases t <;> simp [outline,branch,surround,empty]
    split <;> simp

theorem accept_iff (w : Word) :
    read.accept (read.run w) ↔ events w = surround .codeBlock := by
  rw [Observer.run,fold]
  exact accepted _

end OnlyCode

variable {render : Chars → Word}

theorem Faithful.only_code (h : Faithful render) (xs : Chars) :
    OnlyCode.read.slice Sum.getLeft? (graph render) xs ↔
      ∃ i s, (parse (String.mk xs)).trees = [.code i s] := by
  have obs (u : Chars) : OnlyCode.read.accept (OnlyCode.read.run (render u)) ↔
      ∃ i s, (parse (String.mk u)).trees = [.code i s] := by
    rw [OnlyCode.accept_iff,h.tree,OnlyCode.outline_iff]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,ok,e⟩
    have eq := (h.raw u).symm.trans e
    subst u
    exact (obs _).mp ok
  · intro ok
    exact ⟨_,⟨_,rfl⟩,(obs _).mpr ok,h.raw _⟩

theorem Faithful.fence (h : Faithful render) (n : Nat) (ms : List Nat) (hn : 3 ≤ n) :
    OnlyCode.read.slice Sum.getLeft? (graph render) (Multi.source n ms) ↔
      ∀ m ∈ ms, m < n :=
  (h.only_code _).trans (FenceIG.only_code_iff n ms hn)

theorem Faithful.not_mcfl (h : Faithful render) : ¬ MCFL (graph render) :=
  OnlyCode.read.not_mcfl Sum.getLeft? _ h.fence

theorem not_mcfl : ¬ MCFL language := faithful.not_mcfl

theorem not_conventional : ¬ Conventional language :=
  fun h => not_mcfl h.mcfl

/-- On the regular source template, the only-code observation yields
precisely the words of a ten-rule IG, including the two boundary tags. -/
def framed (xs : Chars) : Word :=
  .inr (.inr (true,.codeBlock)) :: xs.map Sum.inl ++ [.inr (.inr (false,.codeBlock))]

def fragment (w : Word) : Prop :=
  ∃ xs, (∃ n ms, xs = Multi.source n ms ∧ 3 ≤ n) ∧ OnlyCode.read.slice Sum.getLeft? language xs ∧ w = framed xs

def fragmentIG := FenceIG.grammar [(Sum.inr (true,Kind.codeBlock) : Tag)] [.inr (false,.codeBlock)]

theorem fragment_iff (w : Word) :
    fragment w ↔ FenceIG.language [.inr (true,.codeBlock)] [.inr (false,.codeBlock)] w := by
  constructor
  · rintro ⟨_,⟨n,ms,rfl,hn⟩,ok,rfl⟩
    exact ⟨n,ms,hn,(faithful.fence n ms hn).mp ok,rfl⟩
  · rintro ⟨n,ms,hn,ok,rfl⟩
    exact ⟨_,⟨n,ms,rfl,hn⟩,(faithful.fence n ms hn).mpr ok,rfl⟩

theorem fragment_separation : IG.Indexed fragment ∧ ¬ MCFL fragment := by
  have eq := funext fun w => propext (fragment_iff w)
  rw [eq]
  exact FenceIG.separation ..

end CM.Surface
