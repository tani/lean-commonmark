import Lean

/-!
# Closed, dependently typed term graphs

A file is a telescope. Inside a rule, references to nodes are backward
edges, binder occurrences use de Bruijn indices, and global references
must resolve in the preceding telescope. The only nonlogical external
operations are String.hash and System.Platform.getNumBits. There is no
evaluation of source text, host function literal or external-call opcode.

Typing is extrinsic. The elaborated type and body of each production are
submitted together to the kernel. The client must also specify the entry
type. See Loader for the separate native library sharing check.
-/
namespace CM.Transducer.DSL
open Lean

def label (j : Json) : Except String Name := do
  if let .arr a := j then
    let mut n := Name.anonymous
    for c in a do
      if let .str s := c then n := n.str s else n := n.num (← c.getNat?)
    return n
  fromJson? j

/-- Universe expressions contain no metavariables. -/
partial def universeOf : Json → Except String Level
  | .num 0 => pure .zero
  | .obj o => return .param (← label (← (Json.obj o).getObjVal? "param"))
  | .arr #[u] => return .succ (← universeOf u)
  | .arr #[u,v] => return .max (← universeOf u) (← universeOf v)
  | .arr #[u,v,.null] => return .imax (← universeOf u) (← universeOf v)
  | _ => throw "invalid universe"

def binderOf (j : Json) : Except String BinderInfo := do
  match ← j.getNat? with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "invalid binder"

structure Scope where
  symbols : NameMap Name := {}
  records : NameSet := {}

/-- Only names bound earlier in this file can be referenced. -/
def Scope.lookup (s : Scope) (id : Json) : Except String Name := do
  let n : Name ← label id
  let some k := s.symbols.find? n | throw s!"unbound rule {n}"
  return k

def readNode (s : Scope) (xs : Array Expr) (j : Json) : Except String Expr := do
  let prev := fun (k : Json) => do
    let i ← k.getNat?
    if h : i < xs.size then pure xs[i] else throw s!"invalid backward edge {i}"
  match (← j.getArr?).toList with
  | [.str "v",i] => return .bvar (← i.getNat?)
  | [.str "s",u] => return .sort (← universeOf u)
  | [.str "n",k] => return .lit (.natVal (← k.getNat?))
  | [.str "t",.str t] => return .lit (.strVal t)
  | .str "r" :: id :: us => return .const (← s.lookup id) (← us.mapM universeOf)
  | [.str "p",id,i,x] =>
    let n ← s.lookup id
    unless s.records.contains n do throw s!"not an inductive type {n}"
    return .proj n (← i.getNat?) (← prev x)
  | [.str "a",f,x] => return .app (← prev f) (← prev x)
  | [.str "l",bi,t,b] => return .lam `x (← prev t) (← prev b) (← binderOf bi)
  | [.str "f",bi,t,b] => return .forallE `x (← prev t) (← prev b) (← binderOf bi)
  | [.str "w",t,v,b] => return .letE `x (← prev t) (← prev v) (← prev b) false
  | _ => throw "unknown instruction or invalid operands"

def readRule (s : Scope) (t v code : Json) : Except String (Expr × Expr) := do
  let mut xs := #[]
  for op in ← code.getArr? do
    xs := xs.push (← readNode s xs op)
  let some ty := xs[← t.getNat?]? | throw "missing rule type"
  let some val := xs[← v.getNat?]? | throw "missing rule body"
  if ty.hasLooseBVars || val.hasLooseBVars then throw "open rule"
  return (ty,val)

/-- An ordinary definition cannot be admitted as an atomic operation,
even when its name occurs in the parser library. -/
def atom (env : Environment) (s : Scope) (n : Name) : Except String Scope := do
  let some ci := env.find? n | throw s!"unknown atom {n}"
  if ci.isUnsafe then throw s!"unsafe atom {n}"
  let s := {s with symbols := s.symbols.insert n n}
  match ci with
  | .inductInfo _ => return {s with records := s.records.insert n}
  | .ctorInfo _ | .recInfo _ | .thmInfo _ => return s
  | .opaqueInfo _ =>
    if n == ``String.hash || n == ``System.Platform.getNumBits then return s
    throw s!"forbidden opaque operation {n}"
  | _ => throw s!"forbidden host operation {n}"

end CM.Transducer.DSL
