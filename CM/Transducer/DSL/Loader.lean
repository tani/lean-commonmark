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

/-- Reduce generated pattern dispatch before compiling the surrounding
production. This keeps recursive calls in tail position. Only unfold
previously installed DSL bodies, never a reference implementation. -/
private def specialize (env : Environment) (ns : Name) (body : Expr) : CoreM Expr := do
  let expanded := body.replace fun e => do
    let .const n us := e | none
    guard (ns.isPrefixOf n)
    let .str _ last := n | none
    guard (last.startsWith "match_" || env.isProjectionFn (n.replacePrefix ns .anonymous))
    let .defnInfo d ← env.find? n | none
    return d.value.instantiateLevelParams d.levelParams us
  pure expanded

private def install (ns : Name) (s : Scope) (name : Name)
    (params : List Name) (ty body : Expr) (loop : Option Json) : CoreM Scope := do
  let env ← getEnv
  if library env name || isCasesOnRecursor env name then
    if loop.isSome then throwError "unexpected recursive library rule"
    let some (.defnInfo d) := env.find? name | throwError "bad library rule {name}"
    let original := fun (e : Expr) => e.replace fun
      | .const k us => if ns.isPrefixOf k then some (.const (k.replacePrefix ns .anonymous) us) else none
      | _ => none
    unless d.safety == .safe && d.levelParams == params &&
        (clean d.type).eqv (original ty) && (clean d.value).eqv (original body) do
      throwError "library sharing mismatch at {name}"
    return {s with symbols := s.symbols.insert name name}
  let fresh := ns ++ name
  let body ← specialize env ns body
  addDecl (.defnDecl {
    name := fresh, levelParams := params, type := ty,
    value := body, hints := .regular 1, safety := .safe})
  if let some row := loop then
    let #[.str "rule",id,us,t,v,code] ← unwrap row.getArr? | throwError "bad loop"
    let self := name ++ `_unsafe_rec
    unless (← unwrap (label id)) == self && (← unwrap (us.getArr? >>= fun a => a.toList.mapM label)) == params do
      throwError "invalid recursive binder {name}"
    let entry := ns ++ self
    let nested := {s with symbols := s.symbols.insert self entry}
    let (rt,rv) ← unwrap (readRule nested t v code)
    let rv ← specialize env ns rv
    unless rt.eqv ty do throwError "recursive type mismatch {name}"
    -- Check the equation with a bound self parameter in the safe kernel.
    let abstracted := rv.replace fun e => if e.isConstOf entry then some (mkFVar ⟨entry⟩) else none
    addDecl (.defnDecl {
      name := fresh ++ `equation,levelParams := params,type := mkForall `self .default ty ty,
      value := mkLambda `self .default ty (abstracted.abstract #[mkFVar ⟨entry⟩]),
      hints := .regular 1,safety := .safe})
    addDecl (.mutualDefnDecl [{
      name := entry,levelParams := params,type := ty,value := rv,
      hints := .regular 1,safety := .partial,all := [entry]}])
    compileDecls [entry]
  else if !["_unary","_sizeOf_1","_sizeOf_inst","below","brecOn"].contains (match name with | .str _ k => k | _ => "") then
    compileDecls [fresh]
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
    | #[.str "rule",_,params,t,v,code] | #[.str "rule",_,params,t,v,code,_] =>
      let (ty,body) ← unwrap ((readRule scope t v code).mapError (fun e => s!"{n}: {e}"))
      scope ← install ns scope n (← unwrap (params.getArr? >>= fun a => a.toList.mapM label)) ty body row[6]?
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
