import CM.Fence
import CM.Sync.Document
import CM.Ext.Probe

/-!
# A regular test and a length for the literal field of a two-line fence

The regular condition checks the entire serialized document, allowing only
a run of tilde glyphs before the LF of its literal. The remaining condition
counts those glyphs. Neither test assumes a particular packet layout.
-/
namespace CM.Sync.Choices
open TreeCodec IG PEG.Finite

def body (m : Nat) : Surface.Document := ⟨[],[.code "" (String.mk (ticks m ++ ['\n']))]⟩

private def bits : Domain Bool := ⟨[false,true], by intro b; cases b <;> decide⟩

/-- Match exactly the empty suffix. -/
private def doneTest : Probe Symbol Bool :=
  Probe.dfa ⟨bits.values,bits.all,fun _ _ => false,true⟩ id

private theorem done_iff (xs : Tape) : doneTest.run xs = true ↔ xs = [] := by
  cases xs <;> simp [doneTest,Probe.dfa,Look.DFA.run]

private def consTest (s : Symbol) (p : Probe Symbol Bool) : Probe Symbol Bool :=
  ⟨fun xs => match xs with
    | [] => false
    | x::ys => decide (x = s) && p.run ys, by
    obtain ⟨Q,m,f,h⟩ := p.finite
    let d := Domain.prod ⟨m.states,m.all⟩ bits
    let a : Look.DFA (Q × Bool) Symbol :=
      ⟨d.values,d.all,fun x q => (m.step x q.1, decide (x = s) && f q.1), (m.eof,false)⟩
    have aux (xs : Tape) : (a.run xs).1 = m.run xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (m.step x) ih
    refine ⟨_,a,Prod.snd,fun xs => ?_⟩
    cases xs with
    | nil => rfl
    | cons x xs =>
      change (decide (x = s) && f (a.run xs).1) = (decide (x = s) && p.run xs)
      rw [aux,h]⟩

private def prefixTest : Tape → Probe Symbol Bool → Probe Symbol Bool
  | [],p => p
  | x::xs,p => consTest x (prefixTest xs p)

private theorem prefix_iff (u : Tape) (p : Probe Symbol Bool) (xs : Tape) :
    (prefixTest u p).run xs = true ↔ ∃ ys, xs = u ++ ys ∧ p.run ys = true := by
  induction u generalizing xs with
  | nil => simp [prefixTest]
  | cons a u ih =>
    cases xs with
    | nil => simp [prefixTest,consTest]
    | cons x xs =>
      change (decide (x = a) && (prefixTest u p).run xs) = true ↔ _
      simp [ih,and_assoc]

private def fixed (u : Tape) := prefixTest u doneTest

private theorem fixed_iff (u xs : Tape) : (fixed u).run xs = true ↔ xs = u := by
  simp [fixed,prefix_iff,done_iff]

private def starRun (s : Symbol) (p : Probe Symbol Bool) : Tape → Bool
  | [] => p.run []
  | x::xs => p.run (x::xs) || (decide (x = s) && starRun s p xs)

/-- Prepend a Kleene star of one symbol to a regular suffix test. -/
private def starTest (s : Symbol) (p : Probe Symbol Bool) : Probe Symbol Bool :=
  ⟨starRun s p, by
    obtain ⟨Q,m,f,h⟩ := p.finite
    let d := Domain.prod ⟨m.states,m.all⟩ bits
    let a : Look.DFA (Q × Bool) Symbol :=
      ⟨d.values,d.all,fun x q =>
        (m.step x q.1, f (m.step x q.1) || (decide (x = s) && q.2)),
       (m.eof,f m.eof)⟩
    have aux (xs : Tape) : a.run xs = (m.run xs,starRun s p xs) := by
      induction xs with
      | nil => exact congrArg (Prod.mk m.eof) (h [])
      | cons x xs ih =>
        rw [Look.DFA.run_cons,ih,starRun,← h]
        rfl
    refine ⟨_,a,Prod.snd,fun xs => ?_⟩
    rw [aux]⟩

private theorem star_iff (s : Symbol) (u xs : Tape) :
    (starTest s (fixed u)).run xs = true ↔ ∃ m, xs = List.replicate m s ++ u := by
  change starRun s (fixed u) xs = true ↔ _
  induction xs with
  | nil =>
    rw [starRun,fixed_iff]
    refine ⟨fun h => ⟨0,h⟩,?_⟩
    rintro ⟨_|n,e⟩
    · exact e
    · simp [List.replicate_succ] at e
  | cons x xs ih =>
    rw [starRun,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,fixed_iff,ih]
    constructor
    · rintro (e|⟨rfl,n,e⟩)
      · exact ⟨0,e⟩
      · exact ⟨n+1,by rw [List.replicate_succ,List.cons_append,e]⟩
    · rintro ⟨_|n,e⟩
      · exact .inl e
      · rw [List.replicate_succ,List.cons_append,List.cons.injEq] at e
        exact .inr ⟨e.1,n,e.2⟩

private def tape (w : Word) : Tape := (payload w).flatMap fun p => p.2.data
private def replay (w : Word) := (payload w).any fun p => p.1

private theorem direct_iff (w : Word) (d : Surface.Document) :
    direct w = some d ↔ replay w = false ∧ tape w = encode d := by
  change (if replay w then none else decode (tape w)) = some d ↔ _
  cases e : replay w <;> simp [decode_iff]

/-- A single source transition runs through the symbols of its packet.
The extra bit rejects replay markers, even when their packets are empty. -/
private def fields (p : Probe Symbol Bool) : Probe Letter Bool :=
  ⟨fun w => !replay w && p.run (tape w), by
    obtain ⟨Q,m,f,h⟩ := p.finite
    let d := Domain.prod ⟨m.states,m.all⟩ bits
    let a : Look.DFA (Q × Bool) Letter :=
      ⟨d.values,d.all,fun x q =>
        (x.2.2.2.data.foldr m.step q.1, x.2.2.1 || q.2), (m.eof,false)⟩
    have aux (w : Word) : a.run w = (m.run (tape w),replay w) := by
      induction w with
      | nil => rfl
      | cons x xs ih =>
        rw [Look.DFA.run_cons,ih]
        simp [a,replay,tape,payload,Look.DFA.run,List.foldr_append]
    refine ⟨_,a,fun q => !q.2 && f q.1,fun w => ?_⟩
    simp only [aux,h]⟩

def test (d : Surface.Document) : Probe Letter Bool := fields (fixed (encode d))

theorem test_iff (w : Word) (d : Surface.Document) :
    direct w = some d ↔ (test d).run w = true := by
  rw [direct_iff]
  simp [test,fields,fixed_iff]

def emptyTest : Probe Letter Bool := test ⟨[],[.code "" ""]⟩

theorem empty_iff (w : Word) :
    direct w = some ⟨[],[.code "" ""]⟩ ↔ emptyTest.run w = true := test_iff _ _

private def before : Tape := [.tag .doc,.edge (true,.codeBlock),.tag .code,.tag .stop]
private def after : Tape := [.glyph '\n',.tag .stop,.edge (false,.codeBlock),.tag .treesEnd]

private theorem body_encode (m : Nat) :
    encode (body m) = before ++ (List.replicate m (.glyph '~') ++ after) := by
  simp [body,encode,definitions,TreeCodec.blocks,TreeCodec.block,blockKind,TreeCodec.string,before,after,ticks]

def bodyTest : Probe Letter Bool :=
  fields (prefixTest before (starTest (.glyph '~') (fixed after)))

private theorem body_exists (w : Word) :
    bodyTest.run w = true ↔ ∃ m, direct w = some (body m) := by
  simp [bodyTest,fields,prefix_iff,star_iff,direct_iff,body_encode]
  intro _
  constructor
  · rintro ⟨ys,e,n,rfl⟩
    exact ⟨n,e⟩
  · rintro ⟨n,e⟩
    exact ⟨_,e,n,rfl⟩

private def tilde (x : Symbol) := decide (x = .glyph '~')

def glyphs (a : Letter) : Nat := (a.2.2.2.data.filter tilde).length

private theorem glyphs_sum (w : Word) :
    (w.map glyphs).sum = ((tape w).filter tilde).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [tape,payload,glyphs,List.filter_append]

private theorem glyphs_body (w : Word) (m : Nat) (h : direct w = some (body m)) :
    (w.map glyphs).sum = m := by
  rw [glyphs_sum,(direct_iff _ _).mp h |>.2,body_encode]
  have run : (List.replicate m (Symbol.glyph '~')).filter tilde =
      List.replicate m (.glyph '~') := by
    clear h
    induction m with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.filter_cons,ih]; rfl
  rw [List.filter_append,List.filter_append,run,show before.filter tilde = [] by decide,
    show after.filter tilde = [] by decide]
  simp

theorem body_iff (w : Word) (m : Nat) :
    direct w = some (body m) ↔ bodyTest.run w = true ∧ (w.map glyphs).sum = m := by
  rw [body_exists]
  refine ⟨fun h => ⟨⟨m,h⟩,glyphs_body w m h⟩,?_⟩
  rintro ⟨⟨n,h⟩,e⟩
  rw [← e,glyphs_body w n h]
  exact h

end CM.Sync.Choices
