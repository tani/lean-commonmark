import CM.Ext.Refs
import CM.Ext.Look

/-!
# Block dispatch in every interruption and container mode

Eleven properties of a logical line, independent of the open container
and paragraph mode, suffice to select the outer constructor returned by
all ten opening rules. In particular, an indent can yield ordinary text
and the paragraph check can suppress a list item or a complete HTML tag.

The line profile does not retain strings, widths, tag names, or locations.
The theorem concerns the dispatcher after line extraction. It makes no
assumption that a grammar can guess the correct profiles of the raw source.
-/
namespace CM.Whole.Opening
open BlockGrammar

inductive Kind where
  | blank | indented | quote | heading | fence | html | setext | thematic | item | text
  deriving DecidableEq, Repr

def kind : BlockGrammar.Opening → Kind
  | .blank => .blank
  | .indented => .indented
  | .quote _ => .quote
  | .heading .. => .heading
  | .fence _ => .fence
  | .html _ => .html
  | .setext _ => .setext
  | .thematic => .thematic
  | .item _ => .item
  | .text => .text

inductive Test where
  | blank | indent | quote | atx | fence | html | htmlStrong
  | setext | thematic | item | itemStrong
  deriving DecidableEq, Repr

abbrev Facts := Test → Bool

def facts (l : Line) (cs : Chars) (indent : Nat) : Facts
  | .blank => cs.all space
  | .indent => decide (indent ≥ 4)
  | .quote => (quoteMarker l).isSome
  | .atx =>
    let n := (cs.takeWhile (· == '#')).length
    let body := cs.drop n
    (1 ≤ n && n ≤ 6) && (body.isEmpty || space (body.headD 'x'))
  | .fence =>
    match cs.head? with
    | none => false
    | some c =>
      let n := (cs.takeWhile (· == c)).length
      (c == '`' || c == '~') && n ≥ 3 && (c != '`' || !(String.mk (cs.drop n)).contains '`')
  | .html => cs.head? == some '<' && (derive htmlRules (tagLine cs false)).isSome
  | .htmlStrong => cs.head? == some '<' && (derive htmlRules (tagLine cs true)).isSome
  | .setext =>
    match cs.head? with
    | none => false
    | some c => (c == '=' || c == '-') && (cs.dropWhile (· == c)).all space
  | .thematic =>
    match cs.head? with
    | none => false
    | some c =>
      ("-_*".contains c && cs.all (fun d => d == c || space d)) &&
        (cs.filter (· == c)).length ≥ 3
  | .item => (marker l).isSome
  | .itemStrong =>
    match marker l with
    | none => false
    | some m => m.start.getD 1 == 1 && !m.body.blank

def profile (l : Line) : Facts :=
  let p := l.strip 4
  facts l p.chars (p.col - l.col)

def gate (b : Bool) (k : Kind) := if b then some k else none

def offers (f : Facts) (interrupt missing : Bool) : List (Option Kind) := [
  gate (f .blank) .blank,
  gate (f .indent) (if interrupt then .text else .indented),
  gate (f .quote) .quote,
  gate (f .atx) .heading,
  gate (f .fence) .fence,
  gate (if interrupt then f .htmlStrong else f .html) .html,
  gate ((interrupt && !missing) && f .setext) .setext,
  gate (f .thematic) .thematic,
  gate (f .item && (!interrupt || missing || f .itemStrong)) .item,
  some .text
]

private theorem project (rs : List (Rule Context BlockGrammar.Opening)) (x : Context) :
    (derive rs x).map kind =
    (rs.map (fun r => (r.match? x).map kind)).findSome? id := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.match? x <;> simp [derive,h] at ih ⊢
    exact ih

theorem offers_eq (x : Context) :
    openingRules.map (fun r => (r.match? x).map kind) =
    offers (facts x.input.line x.cs x.indent) x.interrupt x.input.missing.isSome := by
  simp only [openingRules,rule,List.map_cons,List.map_nil,offers,List.cons.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,True.intro⟩
  · simp [facts,gate,guard,kind]
    split <;> rfl
  · by_cases h : x.indent ≥ 4
    · cases hi : x.interrupt <;> simp [facts,gate,guard,kind,h,hi]
    · simp [facts,gate,guard,kind,h]
  · simp only [facts]
    cases quoteMarker x.input.line <;> rfl
  · simp only [facts]
    generalize (x.cs.takeWhile (· == '#')).length = n
    cases h : (decide (1 ≤ n) && decide (n ≤ 6)) <;>
      cases k : ((x.cs.drop n).isEmpty || space ((x.cs.drop n).headD 'x')) <;> rfl
  · simp only [facts]
    cases x.cs.head? with
    | none => rfl
    | some c =>
      simp only [Option.bind_eq_bind,Option.bind]
      generalize (x.cs.takeWhile (· == c)).length = n
      cases (c == '`' || c == '~') <;> by_cases h : n ≥ 3 <;>
        cases (c != '`' || !(String.mk (x.cs.drop n)).contains '`') <;>
        simp [gate,guard,h,kind]
  · simp only [facts]
    cases hm : x.interrupt <;> cases (x.cs.head? == some '<') <;>
      cases derive htmlRules (tagLine x.cs false) <;>
      cases derive htmlRules (tagLine x.cs true) <;> rfl
  · simp only [facts]
    cases x.input.missing <;> cases x.interrupt <;>
      cases x.cs.head? <;> try rfl
    rename_i c
    simp only [Option.bind_eq_bind,Option.bind,Option.isNone_none,Bool.and_self,
      guard,↓reduceIte,Option.isSome_none,Bool.not_false,Bool.true_and]
    cases ((c == '=' || c == '-') && (x.cs.dropWhile (· == c)).all space) <;> rfl
  · simp only [facts]
    cases x.cs.head? with
    | none => rfl
    | some c =>
      simp only [Option.bind_eq_bind,Option.bind]
      cases ("-_*".contains c && x.cs.all (fun d => d == c || space d)) <;>
        by_cases h : (x.cs.filter (· == c)).length ≥ 3 <;> simp [gate,guard,h,kind]
  · simp only [facts]
    cases marker x.input.line with
    | none => rfl
    | some m =>
      simp only [Option.bind_eq_bind,Option.bind,Option.isSome_some,Bool.true_and]
      cases (!x.interrupt || x.input.missing.isSome || (m.start.getD 1 == 1 && !m.body.blank)) <;> rfl


def predict (f : Facts) (interrupt missing : Bool) : Kind :=
  ((offers f interrupt missing).findSome? id).getD .text

theorem opening_eq (v : View) (interrupt : Bool) :
    predict (profile v.line) interrupt v.missing.isSome =
      kind (opening v interrupt) := by
  let p := v.line.strip 4
  let x : Context := ⟨v,p.chars,p.col - v.line.col,interrupt⟩
  change ((offers (facts x.input.line x.cs x.indent) x.interrupt
      x.input.missing.isSome).findSome? id).getD .text =
    kind ((derive openingRules x).getD .text)
  rw [← offers_eq,← project]
  cases derive openingRules x <;> rfl

private def tests : List Test :=
  [.blank,.indent,.quote,.atx,.fence,.html,.htmlStrong,.setext,.thematic,.item,.itemStrong]

private theorem every_test (t : Test) : t ∈ tests := by cases t <;> decide

/-- There are at most 2048 line profiles, shared by all four modes. -/
def profiles : List Facts := ExtRefs.functions [false,true] false tests

theorem mem_profiles (f : Facts) : f ∈ profiles :=
  ExtRefs.functions_all [false,true] (by intro b; cases b <;> simp) false tests every_test f

private theorem pairs (xs : List Facts) :
    (xs.map (fun _ => 2 : Facts → Nat)).sum = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem count (ts : List Test) :
    (ExtRefs.functions [false,true] false ts).length = 2 ^ ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [ExtRefs.functions,List.length_flatMap]
    simp [pairs,ih,Nat.pow_succ,Nat.mul_comm]

theorem profiles_count : profiles.length = 2048 := count tests

structure Token where
  facts : Facts
  interrupt : Bool
  missing : Bool
  choice : Kind

def correct (t : Token) : Bool :=
  predict t.facts t.interrupt t.missing == t.choice

def machine : IG.Look.DFA Bool Token where
  states := [false,true]
  all := by intro q; cases q <;> simp
  step t q := correct t && q
  eof := true

theorem machine_ok (w : List Token) : machine.run w = true ↔ ∀ t ∈ w, correct t = true := by
  induction w with
  | nil => exact iff_of_true rfl (by simp)
  | cons t w ih =>
    rw [IG.Look.DFA.run_cons,List.forall_mem_cons]
    change (correct t && machine.run w) = true ↔ _
    rw [Bool.and_eq_true,ih]

structure Trial where
  view : View
  interrupt : Bool
  choice : Kind

def Trial.token (a : Trial) : Token :=
  ⟨profile a.view.line,a.interrupt,a.view.missing.isSome,a.choice⟩

/-- The same regular guard works over any finite indexed grammar supplying
profiles, candidate categories, and inherited dispatch modes. -/
theorem compile_iff {N F : Type} (g : IG.Grammar N F Token) (xs : List Trial) :
    (IG.Look.intersect g machine id).Generates (xs.map Trial.token) ↔
    g.Generates (xs.map Trial.token) ∧
      ∀ t ∈ xs, kind (opening t.view t.interrupt) = t.choice := by
  rw [IG.Look.intersect_iff,id_eq,machine_ok]
  simp [correct,Trial.token,opening_eq]

end CM.Whole.Opening
