import CM.Ext.Priority
import CM.Block

/-!
# The Setext / thematic-break conflict in the executable parser

On a logical line starting with a dash, rules 7 and 8 of
`BlockGrammar.openingRules` (counted from 1) compete. The first six
always decline. The following right-to-left automaton tests this conflict
on the complete remaining input up to LF. The supplied paragraph flag
is finite. The agreement theorem assumes all container prefixes are
present and leaves subsequent list/paragraph choices intact.
-/
namespace CM.IG.Look.Dash
open BlockGrammar

structure Summary where
  white : Bool
  solid : Bool
  mixed : Bool
  count : Fin 4
  deriving DecidableEq, Repr

private def cap (n : Nat) : Fin 4 := ⟨min n 3,by omega⟩

private def summary (cs : Chars) : Summary :=
  ⟨cs.all space, (cs.dropWhile (· == '-')).all space,
    cs.all (fun c => c == '-' || space c), cap (cs.filter (· == '-')).length⟩

private def step (a : Char) (q : Summary) : Summary :=
  if a == '\n' then summary []
  else
    let white := space a && q.white
    ⟨white, if a == '-' then q.solid else white, (a == '-' || space a) && q.mixed,
      if a == '-' then cap (q.count.val+1) else q.count⟩

private def bits := [true,false]
private theorem bit (b : Bool) : b ∈ bits := by cases b <;> decide
private theorem four (n : Fin 4) : n ∈ ([0,1,2,3] : List (Fin 4)) := by
  simp only [List.mem_cons,List.not_mem_nil]
  omega

def machine : DFA Summary Char where
  step := step
  eof := summary []
  states := bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    ([0,1,2,3] : List (Fin 4)).map fun n => ⟨a,b,c,n⟩
  all := by
    rintro ⟨a,b,c,n⟩
    exact List.mem_flatMap.mpr ⟨a, bit a, List.mem_flatMap.mpr ⟨b,bit b,
      List.mem_flatMap.mpr ⟨c,bit c,List.mem_map.mpr ⟨n,four n,rfl⟩⟩⟩⟩

private theorem step_summary (a : Char) (cs : Chars) (h : a ≠ '\n') :
    step a (summary cs) = summary (a :: cs) := by
  have succ (n : Nat) : cap ((cap n).val+1) = cap (n+1) := by
    apply Fin.ext
    simp only [cap]
    omega
  by_cases dash : a = '-'
  · subst a
    simp only [step, summary, List.all_cons, List.dropWhile_cons, List.filter_cons,
      show ('-' == '\n') = false by rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      List.length_cons, succ]
  · simp only [step, summary, List.all_cons, List.dropWhile_cons, List.filter_cons,
      beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr dash, Bool.false_eq_true, ↓reduceIte]

/-- Characters after this line cannot affect its guards. -/
private theorem run_summary (cs suffix : Chars) (clean : '\n' ∉ cs) :
    machine.run (cs ++ '\n' :: suffix) = summary cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.mem_cons,not_or] at clean
    rw [List.cons_append, DFA.run_cons, ih clean.2]
    exact step_summary a cs (Ne.symm clean.1)

inductive Choice where
  | underline | thematic
  deriving Repr, DecidableEq

/-- Intended at dash-led logical lines. The two guards can overlap. -/
def guards (interrupt : Bool) : Cases Choice Summary :=
  [(.underline,fun q => interrupt && q.solid),
   (.thematic,fun q => q.mixed && q.count.val == 3)]

def predict (interrupt : Bool) (stream : Chars) : Option Choice :=
  choose (guards interrupt) (machine.run stream)

private theorem predict_iff (interrupt : Bool) (cs suffix : Chars) (clean : '\n' ∉ cs) :
    predict interrupt (cs ++ '\n' :: suffix) =
    if interrupt && (cs.dropWhile (· == '-')).all space then some .underline
    else if cs.all (fun c => c == '-' || space c) && (cs.filter (· == '-')).length ≥ 3
      then some .thematic else none := by
  have aux (n : Nat) : ((cap n).val == 3) = decide (n ≥ 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq,cap]
    omega
  rw [predict,run_summary _ _ clean]
  simp only [choose,guards,List.findSome?_cons,List.findSome?_nil,summary,aux]
  generalize (interrupt && (cs.dropWhile (· == '-')).all space) = u
  generalize (cs.all (fun c => c == '-' || space c) &&
    decide ((cs.filter (· == '-')).length ≥ 3)) = t
  cases u <;> cases t <;> rfl

/-- When neither guard wins, continue with the original fallback rules. -/
def fallback (cs : Chars) (interrupt : Bool) : Opening :=
  (derive (openingRules.drop 8) ⟨⟨⟨cs,0⟩,none⟩,cs,0,interrupt⟩).getD .text

/-- The two-way ordered test gives exactly the same decision as the actual
opening table on every unindented dash-led line, in either paragraph mode,
regardless of the text following its LF. -/
theorem opening_eq (interrupt : Bool) (xs suffix : Chars) (clean : '\n' ∉ xs) :
    opening ⟨⟨'-' :: xs,0⟩,none⟩ interrupt =
      match predict interrupt ('-' :: xs ++ '\n' :: suffix) with
      | some .underline => .setext 2
      | some .thematic => .thematic
      | none => fallback ('-' :: xs) interrupt := by
  rw [predict_iff interrupt ('-' :: xs) suffix (by simp [clean])]
  let c := Context.mk ⟨⟨'-' :: xs,0⟩,none⟩ ('-' :: xs) 0 interrupt
  let u := openingRules[6]
  let t := openingRules[7]
  have eq : opening ⟨⟨'-' :: xs,0⟩,none⟩ interrupt =
      (derive (u :: t :: openingRules.drop 8) c).getD .text := by rfl
  let solid := (('-' :: xs).dropWhile (· == '-')).all space
  let mixed := ('-' :: xs).all (fun x => x == '-' || space x)
  let count := (('-' :: xs).filter (· == '-')).length
  have hu : u.match? c = if interrupt && solid then some (.setext 2) else none := by
    change (do
      guard (interrupt && (none : Option Frame).isNone)
      let ch ← ('-' :: xs).head?
      guard ((ch == '=' || ch == '-') && (('-' :: xs).dropWhile (· == ch)).all space)
      return Opening.setext (if ch == '=' then 1 else 2)) = _
    cases interrupt <;> cases e : solid <;> simp [guard,solid] at e ⊢ <;> simp_all
  have ht : t.match? c = if mixed && count ≥ 3 then some .thematic else none := by
    have contains : "-_*".contains '-' = true := by
      simp (config := {decide := true}) [String.contains,String.any,String.anyAux]
    change (do
      let ch ← ('-' :: xs).head?
      guard ("-_*".contains ch && ('-' :: xs).all (fun d => d == ch || space d))
      guard ((('-' :: xs).filter (· == ch)).length ≥ 3)
      return Opening.thematic) = _
    simp only [List.head?_cons,Option.bind_eq_bind,Option.bind,contains,Bool.true_and]
    change (do guard (mixed = true); guard (count ≥ 3); return Opening.thematic : Option Opening) = _
    cases mixed <;> by_cases hc : count ≥ 3 <;> simp [hc,guard]
  rw [eq]
  simp only [derive,List.findSome?_cons,hu,ht]
  dsimp only [solid,mixed,count]
  generalize (interrupt && (('-' :: xs).dropWhile (· == '-')).all space) = u'
  generalize (('-' :: xs).all (fun x => x == '-' || space x) &&
    decide ((('-' :: xs).filter (· == '-')).length ≥ 3)) = t'
  cases u' <;> cases t' <;> rfl

end CM.IG.Look.Dash
