import CM.Ext.Probe
import CM.Whole.Dyck

/-!
# Regular tests on the source component

The only source restriction for the reference obstruction is a constant
prefix, an arbitrary word over two characters, and a constant trailer.
In particular this filter cannot check that the parentheses are balanced.
-/
namespace CM.IG.Probe
open PEG.Finite
variable {T A X : Type}

def pull (f : A → Option T) (p : Probe T X) : Probe A X :=
  ⟨fun w => p.run (w.filterMap f),by
    obtain ⟨Q,m,out,h⟩ := p.finite
    let b : Look.DFA Q A :=
      ⟨m.states,m.all,fun a q => match f a with | none => q | some t => m.step t q,m.eof⟩
    refine ⟨Q,b,out,fun w => ?_⟩
    have e : b.run w = m.run (w.filterMap f) := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [Look.DFA.run_cons,ih,List.filterMap_cons]
        cases ha : f a <;> simp [b,ha]
    rw [e,h]⟩

def done : Probe T Bool :=
  ⟨List.isEmpty,Bool,⟨[true,false],by intro b; cases b <;> simp,fun _ _ => false,true⟩,
    id,by intro w; cases w <;> rfl⟩

def follows [DecidableEq T] (c : T) (p : Probe T Bool) : Probe T Bool :=
  ⟨fun w => match w with | [] => false | t :: ts => decide (c = t) && p.run ts,by
    obtain ⟨Q,m,out,h⟩ := p.finite
    let d := Domain.prod ⟨m.states,m.all⟩ (⟨[true,false],by intro b; cases b <;> simp⟩ : Domain Bool)
    let b : Look.DFA (Q × Bool) T := ⟨d.values,d.all,
      fun t s => (m.step t s.1, decide (c = t) && out s.1), (m.eof,false)⟩
    have aux (w : List T) : (b.run w).1 = m.run w := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [Look.DFA.run_cons,Look.DFA.run_cons,← ih]
    refine ⟨_,b,Prod.snd,fun w => ?_⟩
    cases w with
    | nil => rfl
    | cons t ts =>
      change (decide (c = t) && out (b.run ts).1) = _
      rw [aux,h]⟩

def requirePrefix [DecidableEq T] (ts : List T) (p : Probe T Bool) : Probe T Bool :=
  ts.foldr follows p

theorem prefix_iff [DecidableEq T] (ts : List T) (p : Probe T Bool) (w : List T) :
    (requirePrefix ts p).run w = true ↔ ∃ u, w = ts ++ u ∧ p.run u = true := by
  induction ts generalizing w with
  | nil => simp [requirePrefix]
  | cons t ts ih =>
    change (follows t (requirePrefix ts p)).run w = true ↔ _
    cases w with
    | nil => simp [follows]
    | cons x xs =>
      simp only [follows,Bool.and_eq_true,decide_eq_true_eq,ih,List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨rfl,u,e,h⟩; exact ⟨u,⟨rfl,e⟩,h⟩
      · rintro ⟨u,⟨rfl,e⟩,h⟩; exact ⟨rfl,u,e,h⟩

def skipping (test : T → Bool) (p : Probe T X) : Probe T X :=
  ⟨fun w => p.run (w.dropWhile test),by
    obtain ⟨Q,m,out,h⟩ := p.finite
    let d := Domain.prod ⟨m.states,m.all⟩ ⟨m.states,m.all⟩
    let b : Look.DFA (Q × Q) T := ⟨d.values,d.all,
      fun t s => (m.step t s.1, if test t then s.2 else m.step t s.1), (m.eof,m.eof)⟩
    refine ⟨_,b,fun s => out s.2,fun w => ?_⟩
    have e : b.run w = (m.run w,m.run (w.dropWhile test)) := by
      induction w with
      | nil => rfl
      | cons t w ih =>
        rw [Look.DFA.run_cons,ih,List.dropWhile_cons]
        cases kt : test t <;> simp [b,kt]
    simp only [e,h]⟩

end CM.IG.Probe

namespace CM.Whole
open IG.Probe

def trailer := "\n\n[x] [x] [x]".toList
def candidate (w : Chars) := definition w ++ trailer
def paren (c : Char) := c == '(' || c == ')'

def template : IG.Probe Char Bool :=
  requirePrefix "[x]: p".toList (skipping paren (requirePrefix trailer done))

theorem template_iff (xs : Chars) :
    template.run xs = true ↔ ∃ w, Parens w ∧ xs = candidate w := by
  have aux (ys : Chars) : ys.dropWhile paren = trailer ↔ ∃ w, Parens w ∧ ys = w ++ trailer := by
    constructor
    · intro h
      refine ⟨ys.takeWhile paren,?_,?_⟩
      · intro c hc
        have ok := List.all_eq_true.mp (List.all_takeWhile (l := ys) (p := paren)) c hc
        simpa [paren] using ok
      · rw [← h, List.takeWhile_append_dropWhile]
    · rintro ⟨w,hw,rfl⟩
      induction w with
      | nil => rfl
      | cons c w ih =>
        have ok : paren c = true := by simpa [paren] using hw c (by simp)
        rw [List.cons_append,List.dropWhile_cons,if_pos ok]
        exact ih (fun d hd => hw d (by simp [hd]))
  rw [template,prefix_iff]
  simp only [skipping,prefix_iff,done,List.isEmpty_iff]
  constructor
  · rintro ⟨u,rfl,v,h,rfl⟩
    rw [List.append_nil] at h
    obtain ⟨w,hw,rfl⟩ := (aux _).mp h
    exact ⟨w,hw,by simp [candidate,definition]⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w ++ trailer,by simp [candidate,definition],[],
      by simpa using (aux _).mpr ⟨w,hw,rfl⟩,rfl⟩

end CM.Whole
