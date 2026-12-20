import CM.Transducer
import CM.Transducer.DSL.Export

/-! Check both rejection and linkage. Only the test and offline export
tool import the graph exporter. -/
open Lean CM.Transducer.DSL

/--
error: (kernel) declaration type mismatch, 'Negative.bad' has type
  String
but it is expected to have type
  Nat
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  let _ ← load `Negative (String.intercalate "\n" [
    "[\"atom\",\"Nat\"]", "[\"rule\",\"bad\",[],0,1,[[\"r\",\"Nat\"],[\"t\",\"oops\"]]]"])

run_cmd do
  let env ← getEnv
  for n in [``CM.Surface.parse,``CM.Whole.References.dispatch,``CM.Whole.Deferred.step,
      ``CM.Surface.Pending.resolve,``List.map,``Nat.add,``Classical.choice] do
    if let .ok _ := atom env {} n then throwError "allowed a callback {n}"
  for op in [r#"["r","CM.Surface.parse"]"#,r#"["a",0,0]"#,r#"["external","host"]"#,
      r#"["p","String",0,0]"#] do
    if let .ok _ := (Json.parse op >>= readNode {} #[]) then throwError "accepted {op}"
  let j ← IO.ofExcept (Json.parse r#"[["v",0]]"#)
  if let .ok _ := readRule {} (toJson 0) (toJson 0) j then throwError "open body"
  logInfo "DSL | 7 external symbols, 4 malformed nodes, open binder and ill-typed production rejected"

/-- Audit the actual generated computational dependency closure, not
just the surface spelling of labels. Proof terms terminate the walk. -/
partial def auditRule (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | throw (IO.userError s!"unknown {n}")
  if isCasesOnRecursor env n then return
  match ci with
  | .defnInfo d =>
    let some i := env.getModuleIdxFor? n | throw (IO.userError s!"local {n}")
    let m := env.header.moduleNames[i.toNat]!
    unless (`Init).isPrefixOf m || (`Std).isPrefixOf m ||
        (`CM.Transducer.Generated).isPrefixOf n do
      throw (IO.userError s!"unexpected host dependency {n}")
    for k in d.type.getUsedConstants ++ d.value.getUsedConstants do auditRule env k
  | _ => discard (IO.ofExcept (atom env {} n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let env ← getEnv
  let nsGen := `CM.Transducer.Generated
  let loops := env.constants.toList.filterMap fun (n,_) =>
    if nsGen.isPrefixOf n && n == n.getPrefix ++ `_unsafe_rec then some n else none
  unless loops.length == 20 do throwError "unexpected loop count {loops.length}"
  let (_,deps) ← (do
    auditRule env ``CM.Transducer.Generated.CM.Surface.parse
    for n in loops do auditRule env n).run {}
  for n in [``CM.Whole.References.dispatch,``CM.Whole.Deferred.step,``CM.Surface.Pending.resolve] do
    unless deps.contains (`CM.Transducer.Generated ++ n) do throwError "missing {n}"
  let (_,s) ← (Export.collect env ``CM.Surface.parse).run {}
  let text ← IO.FS.readFile "CM/Transducer/CommonMark.td"
  unless text == String.intercalate "\n" s.lines.toList ++ "\n" do
    throwError "stale .td file: regenerate with lake env lean scripts/export_transducer.lean"
  let generated := deps.toList.filter (nsGen.isPrefixOf ·)
  logInfo m!"DSL | {s.lines.size} symbols, {generated.length} reachable generated definitions including {loops.length} recursive equations, export reproducible"
