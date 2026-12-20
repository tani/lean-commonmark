import CM.Ext.Stack
import CM.Ext.Attr
import CM.Ext.StackTest
import CM.Ext.Priority
import CM.Ext.Class
import CM.Ext.Hom
import CM.Ext.RefsLook
import CM.IGSearch

/-!
Executable regression checks for the extension compilers. The example
grammars are acyclic. Even the longest compiled path (stack replacement)
requires fewer than 32 rule applications. Replay every positive witness.
-/
namespace ExtChecks
open CM.IG

private def words {N F : Type} [DecidableEq N] [DecidableEq F]
    (name : String) (g : Grammar N F Char) (yes no : List String) : IO Nat := do
  for w in yes do
    let some cert := g.search 32 w.toList
      | throw (IO.userError s!"{name} rejected {repr w}")
    unless g.check cert w.toList do
      throw (IO.userError s!"{name} invalid certificate for {repr w}")
  for w in no do
    if (g.search 32 w.toList).isSome then
      throw (IO.userError s!"{name} accepted {repr w}")
  return yes.length + no.length

/-- Replace two flags, retain a third, then inspect and consume the result. -/
private def replacement : StackExt.Grammar Nat Bool Char where
  start := 0
  rules := [
    .push 0 [true,false,false] [.inl 1],
    ⟨1,[true,false],[false,true],[.inl 2]⟩,
    ⟨1,[true,true],[false,true],[.inr 'r']⟩,
    .peek 2 [false,true] [.inl 3],
    .peek 2 [false,false] [.inr 'p'],
    .pop 3 [false,true,false] [.inr 'x'],
    .pop 3 [false,true,true] [.inr 's'],
    .pop 3 [false,true,false,true] [.inr 'u']]

namespace Attributes
inductive Kind where | root | leaf deriving DecidableEq
open Kind

private def source : Grammar Kind Unit Char where
  start := root
  rules := [.copy root [.inl leaf,.inl leaf], .copy leaf [.inr 'x'], .copy leaf [.inr 'y']]

private abbrev d : Attr.Signature Kind where
  Inh _ := Bool
  Syn _ := Bool
  values _ := [(false,false),(false,true),(true,false),(true,true)]
  all := by rintro _ ⟨a,b⟩; cases a <;> cases b <;> simp

-- The first leaf inherits the root's request. The second inherits its opposite.
-- Each leaf reports whether it fulfilled its request.
private def allow : Rule d.Node Unit Char → Bool
  | .copy ⟨.root,i,s⟩ [.inl a,.inl b] =>
      a.2.1 == i && b.2.1 != i && s == (a.2.2 && b.2.2)
  | .copy ⟨.leaf,i,s⟩ [.inr c] => s == (i == (c == 'x'))
  | _ => false

local instance : DecidableEq d.Node :=
  fun ⟨x,a⟩ ⟨y,b⟩ =>
    if h : x = y then by
      subst y
      exact if e : a = b then isTrue (by rw [e]) else
        isFalse (fun q => e (eq_of_heq (Sigma.mk.inj q).2))
    else isFalse (fun q => h (Sigma.mk.inj q).1)

def run : IO Nat := do
  let xy := Attr.compile source d allow fun (i,s) => i && s
  let yx := Attr.compile source d allow fun (i,s) => !i && s
  let a ← words "attributes x-first" xy ["xy"] ["xx","yy","yx"]
  let b ← words "attributes y-first" yx ["yx"] ["xx","yy","xy"]
  return a + b
end Attributes

/-- Both stacks have the same top flag. The parity DFA must distinguish
the tails before a pop and restore the correct state afterwards. -/
private def stacks : Grammar Nat Bool Char where
  start := 0
  rules := [.push 0 1 true, .push 0 1 false, .push 1 2 true,
    .pop 2 true [.inr 'o',.inl 3], .pop 2 true [.inr 'e',.inl 3],
    .copy 3 [.inr 'o'], .copy 3 [.inr 'e']]

private def parity : Look.DFA Bool Bool :=
  ⟨[true,false],by intro b; cases b <;> simp, (· != ·), false⟩

private def parityGuard : Look.Guard Nat Bool Char Bool
  | .pop _ _ (.inr c :: _), q | .copy _ [.inr c], q => q == (c == 'o')
  | _, _ => true

/-- The guarded child can produce ε or 'b!'. Its next sibling may also be
empty. The left context 'a' must not be included in the lookahead. -/
private def siblings : Grammar Nat Unit Char where
  start := 0
  rules := [.copy 0 [.inr 'a',.inl 1,.inl 2], .copy 1 [], .copy 1 [.inr 'b',.inr '!'],
    .copy 2 [.inr 'a'], .copy 2 [.inr 'b'], .copy 2 []]

private def startsB : Look.DFA Bool Char :=
  ⟨[true,false],by intro b; cases b <;> simp, fun c _ => c == 'b', false⟩

private def childGuard : Look.Guard Nat Unit Char Bool
  | .copy 1 _, q => q
  | _, _ => true

private def alternatives : Grammar Unit Unit Char where
  start := ()
  rules := [.copy () [.inr 'b',.inr '!'], .copy () [.inr 'b'], .copy () [.inr 'a']]

private def branchGuard : Look.Guard Unit Unit Char Bool
  | .copy _ (.inr 'b' :: _), q => q
  | _, _ => true

private def tokens : Grammar Nat Unit Bool where
  start := 0
  rules := [.push 0 1 (), .pop 1 () [.inr true,.inr false,.inr true]]

open CM CM.ExtRefs in
private def references : IO Nat := do
  let policy : Policy Bool (Event Bool) :=
    ⟨[true,false],by intro b; cases b <;> simp, id, fun _ => none⟩
  let some (k,_) := readLabel "[Straße]".toList | throw (IO.userError "readLabel Straße")
  let some (k',_) := readLabel "[STRASSE]".toList | throw (IO.userError "readLabel STRASSE")
  let some (z,_) := readLabel "[z]".toList | throw (IO.userError "readLabel z")
  let defs : List (Event Bool) := [.define k' true, .plain, .define k false]
  let cases := [
    ("forward", .query k (some true) :: defs, true),
    ("first definition wins", .query k (some false) :: defs, false),
    ("false absence", .query k none :: defs, false),
    ("absence", .query z none :: defs, true),
    ("backward", defs ++ [.query k (some true)], true),
    ("missing", defs ++ [.query z (some true)], false)]
  for (name,events,expected) in cases do
    unless policy.check events == expected do
      throw (IO.userError s!"references failed {name}")
  return cases.length

def run : IO Unit := do
  let mut n ← words "stack replacement" replacement.compile ["x"] ["r","p","s","u",""]
  n := n + (← Attributes.run)
  n := n + (← words "stack DFA" (StackTest.compile stacks parity parityGuard)
    ["oe","eo"] ["oo","ee"])
  n := n + (← words "child lookahead" (Look.compile siblings startsB childGuard)
    ["ab","ab!","ab!b","ab!a"] ["a","aa","aba"])
  -- 'b' has a valid lower-priority rule, but the guard for 'b!' commits.
  n := n + (← words "uncommitted" (Look.compile alternatives startsB branchGuard)
    ["a","b","b!"] [""])
  n := n + (← words "committed" (Look.compile alternatives startsB
    (Look.priority alternatives branchGuard)) ["a","b!"] ["b",""])
  let raw := Classes.compile tokens ['x','X','-'] (· != '-')
  n := n + (← words "token preimage" raw ["x-x","x-X","X-x","X-X"] ["xx","xxx","-x-"])
  let erased := Hom.compile tokens fun t => if t then ['a','b'] else []
  n := n + (← words "erasure" erased ["abab"] ["","ab","ab-ab","abba"])
  n := n + (← references)
  IO.println s!"Extension checks | {n} passed"

end ExtChecks

def main : IO Unit := ExtChecks.run
