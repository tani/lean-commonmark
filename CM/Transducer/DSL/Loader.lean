import CM.Transducer.DSL.Core

namespace CM.Transducer.DSL
open Lean Elab Command

private def unwrap {α} (r : Except String α) : CoreM α :=
  match r with
  | .error msg => throwError msg
  | .ok a => pure a

private partial def clean (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ t => some (clean t)
    | _ => none

/-- Reuse library definitions only after comparing the entire decoded
type and body, up to binder labels and elaborator metadata. This saves
redeclaring the underlying arithmetic, recursors and collection library. -/
private def library (env : Environment) (name : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? name | return false
  let m := env.header.moduleNames[i.toNat]!
  return (`Init).isPrefixOf m || (`Std).isPrefixOf m

private def install (ns : Name) (s : Scope) (name : Name)
    (params : List Name) (ty body : Expr) : CoreM Scope := do
  let env ← getEnv
  if library env name then
    let some (.defnInfo d) := env.find? name | throwError "bad library rule {name}"
    unless d.safety == .safe && d.levelParams == params &&
        (clean d.type).eqv ty && (clean d.value).eqv body do
      throwError "library sharing mismatch at {name}"
    return {s with symbols := s.symbols.insert name name}
  let fresh := ns ++ name
  addDecl (.defnDecl {
    name := fresh, levelParams := params, type := ty,
    value := body, hints := .regular 1, safety := .safe})
  return {s with symbols := s.symbols.insert name fresh}

def load (ns : Name) (text : String) : CoreM Scope := do
  let mut scope : Scope := {}
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let row ← unwrap (Json.parse line >>= Json.getArr?)
    let some id := row[1]? | throwError "missing rule label"
    let n : Name ← unwrap (label id)
    if scope.symbols.contains n then throwError "duplicate label {n}"
    match row with
    | #[.str "atom",_] => scope ← unwrap (atom (← getEnv) scope n)
    | #[.str "rule",_,params,t,v,code] =>
      let (ty,body) ← unwrap ((readRule scope t v code).mapError (fun e => s!"{n}: {e}"))
      scope ← install ns scope n (← unwrap (params.getArr? >>= fun a => a.toList.mapM label)) ty body
    | _ => throwError "malformed production {n}"
  return scope

/-- Ask the kernel to validate a closed equality by conversion. Failure
to typecheck Eq.refl is a compilation error. The theorem is not an axiom. -/
def certify (name left right : Name) : CoreM Unit := do
  let ci ← getConstInfo right
  let t := ci.type
  let x := mkConst right
  let y := mkConst left
  addDecl (.thmDecl {
    name,levelParams := [],
    type := mkApp3 (mkConst ``Eq [.succ .zero]) t y x,
    value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) t x})

end CM.Transducer.DSL
