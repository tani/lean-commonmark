import CM.Ext.PEG
import CM.Ext.Priority

/-!
# Typed tests on the unread suffix

Only the ordinary runner survives extraction. A certificate asserts the
existence of a finite right-to-left automaton with the same observations.
In particular the output type need not be finite. The *image* must be.
-/
namespace CM.IG

def Regular {T X : Type} (read : List T → X) : Prop :=
  ∃ (Q : Type) (m : Look.DFA Q T) (decode : Q → X),
    ∀ xs, decode (m.run xs) = read xs

structure Probe (T X : Type) where
  run : List T → X
  finite : Regular run

namespace Probe
open PEG.Finite
variable {T X Y K Q : Type}

def dfa (m : Look.DFA Q T) (f : Q → X) : Probe T X :=
  ⟨fun xs => f (m.run xs), Q, m, f, fun _ => rfl⟩

def const (x : X) : Probe T X :=
  ⟨fun _ => x, Unit, ⟨[()], by simp, fun _ _ => (), ()⟩, fun _ => x, fun _ => rfl⟩

def map (f : X → Y) (p : Probe T X) : Probe T Y :=
  ⟨fun xs => f (p.run xs), by
    obtain ⟨S,m,g,h⟩ := p.finite
    exact ⟨S,m,f ∘ g,fun xs => congrArg f (h xs)⟩⟩

def zip (p : Probe T X) (q : Probe T Y) : Probe T (X × Y) :=
  ⟨fun xs => (p.run xs, q.run xs), by
    obtain ⟨S,m,f,h⟩ := p.finite
    obtain ⟨R,n,g,k⟩ := q.finite
    let d := Domain.prod ⟨m.states,m.all⟩ ⟨n.states,n.all⟩
    let a : Look.DFA (S × R) T :=
      ⟨d.values,d.all,fun c s => (m.step c s.1,n.step c s.2),(m.eof,n.eof)⟩
    refine ⟨S × R,a,fun s => (f s.1,g s.2),fun xs => ?_⟩
    have e : a.run xs = (m.run xs,n.run xs) := by
      induction xs with
      | nil => rfl
      | cons c xs ih => rw [Look.DFA.run_cons,ih]; rfl
    simp only [e,h,k]⟩

def neg (p : Probe T Bool) : Probe T Bool := p.map (!·)
def conj (p q : Probe T Bool) : Probe T Bool := (p.zip q).map fun s => s.1 && s.2
def disj (p q : Probe T Bool) : Probe T Bool := (p.zip q).map fun s => s.1 || s.2

/-- Short-circuit on the first successful test. No later arm is evaluated. -/
def first : List (K × Probe T Bool) → Probe T (Option K)
  | [] => const none
  | (k,p)::ps =>
    let rest := first ps
    ⟨fun xs => if p.run xs then some k else rest.run xs, by
      exact ((p.zip rest).map (fun s => if s.1 then some k else s.2)).finite⟩

theorem first_iff (ps : List (K × Probe T Bool)) (w : List T) (k : K) :
    (first ps).run w = some k ↔ Look.Winner w (ps.map fun (a,p) => (a,p.run)) k := by
  rw [← Look.choose_iff]
  suffices (first ps).run w = Look.choose (ps.map fun (a,p) => (a,p.run)) w by rw [this]
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨b,p⟩ := a
    cases h : p.run w <;> simp [first,h,ih,Look.choose]

/-- Run a probe at the position chosen by a committed PEG match. -/
def after (p : PEG) (q : Probe Char X) : Probe Char (Option X) :=
  ⟨suffix p q.run, by
    obtain ⟨S,m,f,h⟩ := q.finite
    let domain : Domain S := ⟨m.states,m.all⟩
    obtain ⟨a,ha⟩ := machine p domain
    let d := domain.prod a.states
    let b : Look.DFA (S × a.Q) Char :=
      ⟨d.values,d.all,fun c s => (m.step c s.1,a.step c s.1 s.2),(m.eof,a.eof)⟩
    refine ⟨S × a.Q,b,fun s => (finish s.1 (a.out s.2)).map f,fun xs => ?_⟩
    have e : b.run xs = (m.run xs, a.scan m.run xs) := by
      induction xs with
      | nil => rfl
      | cons c xs ih => rw [Look.DFA.run_cons,ih]; rfl
    simp only [e,ha m.run xs,finish_eq,suffix]
    cases p.run xs <;> simp [h]⟩

/-- Direct PEG execution. The automata above are never built at run time. -/
@[inline] def peg (p : PEG) : Probe Char Bool :=
  ⟨fun xs => (p.run xs).isSome, by
    have eq : (fun xs => (p.run xs).isSome) =
        ((after p (const ())).map Option.isSome).run := by
      funext xs
      simp [map, after, suffix]
    rw [eq]
    exact Probe.finite _⟩

theorem peg_iff (p : PEG) (xs : Chars) :
    (peg p).run xs = true ↔ ∃ n ys, PEG.Judges p xs (some (n,ys)) := by
  simp [peg, PEG.judges_iff, Option.isSome_iff_exists]

end Probe
end CM.IG
