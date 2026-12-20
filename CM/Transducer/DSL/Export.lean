import Lean

/-! Offline front end. Only the generated finite graph is consumed by the
loader. Types and values are encoded using the same local DAG. -/
namespace CM.Transducer.DSL.Export
open Lean

def label (n : Name) : Json := Id.run do
  let j := toJson n
  if (fromJson? j).toOption == some n then return j
  return Json.arr (n.components.toArray.map fun
    | .num _ i => toJson i
    | .str _ s => toJson s
    | .anonymous => Json.null)

def level : Level → Json
  | .zero => toJson 0
  | .param n => Json.mkObj [("param",label n)]
  | .succ u => .arr #[level u]
  | .max u v => .arr #[level u,level v]
  | .imax u v => .arr #[level u,level v,Json.null]
  | .mvar _ => .null

structure Graph where
  ids : Std.HashMap Expr Nat := {}
  nodes : Array Json := #[]

def binder : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

partial def node (e : Expr) : StateT Graph (Except String) Json := do
  if let some i := (← get).ids[e]? then return toJson i
  let op ← match e with
    | .mdata _ t => return ← node t
    | .bvar i => pure #[Json.str "v",toJson i]
    | .sort u => pure #[Json.str "s",level u]
    | .lit (.natVal n) => pure #[Json.str "n",toJson n]
    | .lit (.strVal s) => pure #[Json.str "t",toJson s]
    | .const n us => pure (#[Json.str "r",label n] ++ (us.map level).toArray)
    | .app f x => pure #[Json.str "a",← node f,← node x]
    | .proj n i x => pure #[Json.str "p",label n,toJson i,← node x]
    | .lam _ t b bi => pure #[Json.str "l",toJson (binder bi),← node t,← node b]
    | .forallE _ t b bi => pure #[Json.str "f",toJson (binder bi),← node t,← node b]
    | .letE _ t v b _ => pure #[Json.str "w",← node t,← node v,← node b]
    | _ => throw "metavariable or free variable"
  let i := (← get).nodes.size
  modify fun s => ⟨s.ids.insert e i,s.nodes.push (.arr op)⟩
  return toJson i

def encode (d : DefinitionVal) : Except String Json := do
  let (t,s) ← (node d.type).run {}
  let (v,s) ← (node d.value).run s
  return .arr #[Json.str "rule",label d.name,toJson (d.levelParams.map label),t,v,.arr s.nodes]

structure Out where
  seen : NameSet := {}
  lines : Array String := #[]

partial def collect (env : Environment) (n : Name) : StateT Out IO Unit := do
  if (← get).seen.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := env.find? n | throw (IO.userError s!"unknown {n}")
  let line ← match ci with
    | .defnInfo d =>
      for k in d.type.getUsedConstants ++ d.value.getUsedConstants do collect env k
      let base ← IO.ofExcept (encode d)
      -- Keep Lean's executable recursive equation next to the total
      -- kernel term. Only its own name may form a back edge.
      if !(`CM).isPrefixOf n && !(`_private.CM).isPrefixOf n then pure base
      else
        match env.find? (n ++ `_unsafe_rec) with
        | some (.defnInfo loop) =>
          for k in loop.type.getUsedConstants ++ loop.value.getUsedConstants do
            if k != loop.name then collect env k
          let extra ← IO.ofExcept (encode loop)
          pure (.arr ((← IO.ofExcept base.getArr?).push extra))
        | _ => pure base
    | _ => pure (Json.arr #[Json.str "atom",label n])
  modify fun s => {s with lines := s.lines.push line.compress}

def save (env : Environment) (n : Name) (path : System.FilePath) : IO Unit := do
  let (_,s) ← (collect env n).run {}
  IO.FS.writeFile path (String.intercalate "\n" s.lines.toList ++ "\n")

end CM.Transducer.DSL.Export
