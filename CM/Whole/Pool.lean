import CM.Whole.Code
import CM.Parser

/-!
# Lossless target sharing for the full document graph

A symbol table contains the first definition of each key, obtained from
the source without parsing inline syntax. Every equal value can share a
key, even a direct link with exactly that value. The choice is deterministic
for the given environment; it does not reconstruct the spelling of a
shortcut from the resolved AST. The original spelling is on the source tape.

A target field (key,"") is an indirect reference. An unshared target is
(url,"!" ++ title), so that even an empty title cannot be misread as a key.
The example of three links admits an ordinary CFG under this representation.
No indexed upper bound for arbitrary shared documents is assumed.
-/
namespace CM.Whole.Sharing

def dictionary (xs : Chars) : Refs :=
  (CM.blocks (normalize (String.mk xs))).2

def same (env : Refs) (t : Target) (k : String) : Bool :=
  match env[k]? with
  | none => false
  | some u => u.url == t.url && u.title == t.title

theorem same_iff (env : Refs) (t : Target) (k : String) :
    same env t k = true ↔ env[k]? = some t := by
  cases t with
  | mk u v =>
    unfold same
    cases env[k]? with
    | none => simp
    | some t => cases t; simp

def pack (env : Refs) (t : Target) : Target :=
  match env.keys.find? (same env t) with
  | some key => ⟨key,""⟩
  | none => ⟨t.url,String.mk ('!' :: t.title.toList)⟩

def unpack (env : Refs) (t : Target) : Target :=
  match t.title.toList with
  | [] => env[t.url]?.getD t
  | _ :: title => ⟨t.url,String.mk title⟩

theorem unpack_pack (env : Refs) (t : Target) : unpack env (pack env t) = t := by
  unfold pack
  cases e : env.keys.find? (same env t) with
  | none => rfl
  | some k =>
    change env[k]?.getD _ = _
    rw [(same_iff env t k).mp (List.find?_some e)]
    rfl

mutual
  def node (f : Target → Target) : Inline → Inline
    | .emph xs => .emph (nodes f xs)
    | .strong xs => .strong (nodes f xs)
    | .link d xs => .link (f d) (nodes f xs)
    | .image d xs => .image (f d) (nodes f xs)
    | x => x
  def nodes (f : Target → Target) : List Inline → List Inline
    | [] => []
    | x :: xs => node f x :: nodes f xs
end

mutual
  def branch (f : Target → Target) : Tree → Tree
    | .para xs => .para (nodes f xs)
    | .heading n xs => .heading n (nodes f xs)
    | .quote ts => .quote (forest f ts)
    | .list n b items => .list n b (rows f items)
    | t => t
  def forest (f : Target → Target) : Document → Document
    | [] => []
    | t :: ts => branch f t :: forest f ts
  def rows (f : Target → Target) : List Document → List Document
    | [] => []
    | d :: ds => forest f d :: rows f ds
end

variable (env : Refs)

mutual
  theorem node_cancel (x : Inline) : node (unpack env) (node (pack env) x) = x := by
    cases x <;> simp only [node,nodes_cancel,unpack_pack]
  theorem nodes_cancel (xs : List Inline) : nodes (unpack env) (nodes (pack env) xs) = xs := by
    cases xs <;> simp only [nodes,node_cancel,nodes_cancel]
end

mutual
  theorem branch_cancel (t : Tree) : branch (unpack env) (branch (pack env) t) = t := by
    cases t <;> simp only [branch,nodes_cancel,forest_cancel,rows_cancel]
  theorem forest_cancel (ts : Document) : forest (unpack env) (forest (pack env) ts) = ts := by
    cases ts <;> simp only [forest,branch_cancel,forest_cancel]
  theorem rows_cancel (ds : List Document) : rows (unpack env) (rows (pack env) ds) = ds := by
    cases ds <;> simp only [rows,forest_cancel,rows_cancel]
end

def write (xs : Chars) (d : Document) : Word :=
  encode xs (forest (pack (dictionary xs)) d)

/-- CLI specialization. Reuse the environment of the same block parse. -/
def renderTape (s : String) : Word :=
  let (bs,r) := CM.blocks (normalize s)
  encode s.toList (forest (pack r) (bs.map (resolveBlock (inlines r))))

theorem renderTape_eq (s : String) :
    renderTape s = write s.toList (CM.parse s) := by
  unfold renderTape write dictionary CM.parse
  rw [show String.mk s.toList = s from rfl]

end CM.Whole.Sharing
