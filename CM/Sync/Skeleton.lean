import CM.Sync.Shape

/-!
# Reconstructing the branching structure without lexical data

Forests use the first-child, next-sibling representation. The decoder
has no access to source text, lexical values, roles, or the parser.
-/
namespace CM.Sync.Skeleton
open Surface

inductive Forest where
  | nil
  | node (kind : Kind) (children rest : Forest)
  deriving BEq, Repr, Inhabited

def write : Forest → List Edge → List Edge
  | .nil, es => es
  | .node k cs ts, es => (true,k) :: write cs ((false,k) :: write ts es)

abbrev Stack := List (Kind × Forest)

def scan : List Edge → Forest → Stack → Option Forest
  | [], tree, [] => some tree
  | [], _, _::_ => none
  | (false,k)::es, tree, stack => scan es .nil ((k,tree)::stack)
  | (true,_)::_, _, [] => none
  | (true,k)::es, tree, (h,rest)::stack =>
    if k = h then scan es (.node k tree rest) stack else none

def decode (es : List Edge) := scan es.reverse .nil []

private theorem write_append (t : Forest) (es : List Edge) :
    write t es = write t [] ++ es := by
  induction t generalizing es with
  | nil => rfl
  | node k cs ts ic it =>
    simp only [write]
    rw [ic, it es, ic ((false,k)::write ts [])]
    simp

private theorem scan_write (t : Forest) (rest : List Edge) (s : Stack) :
    scan ((write t []).reverse ++ rest) .nil s = scan rest t s := by
  induction t generalizing rest s with
  | nil => rfl
  | node k cs ts ic it =>
    rw [write,write_append cs]
    simp only [List.reverse_cons,List.reverse_append,List.append_assoc,List.cons_append,
      List.nil_append]
    rw [it,scan,ic,scan,if_pos rfl]

theorem roundtrip (t : Forest) : decode (write t []) = some t := by
  simpa [decode,scan] using scan_write t [] []

mutual
  def inline : Surface.Inline → Forest
    | .emph xs | .strong xs | .link _ xs | .image _ xs => inlines xs
    | _ => .nil
  def inlines : List Surface.Inline → Forest
    | [] => .nil
    | x::xs => .node (TreeCodec.spanKind x) (inline x) (inlines xs)
end

mutual
  def children : Surface.Tree → Forest
    | .para xs | .heading _ xs => inlines xs
    | .quote ts => forest ts
    | .list _ _ ts => entries ts
    | _ => .nil
  def forest : List Surface.Tree → Forest
    | [] => .nil
    | t::ts => .node (TreeCodec.blockKind t) (children t) (forest ts)
  def entries : List (List Surface.Tree) → Forest
    | [] => .nil
    | ts::rest => .node .item (forest ts) (entries rest)
end

mutual
  private theorem inline_eq (x : Surface.Inline) (es : List Edge) :
      (true,TreeCodec.spanKind x) :: write (inline x) ((false,TreeCodec.spanKind x)::es) =
      leaf x ++ es := by
    cases x with
    | emph xs | strong xs | link _ xs | image _ xs =>
      simp [TreeCodec.spanKind,inline,leaf,surround,inlines_eq xs]
    | _ => simp [TreeCodec.spanKind,inline,write,leaf,surround]
  termination_by sizeOf x
  private theorem inlines_eq (xs : List Surface.Inline) (es : List Edge) :
      write (inlines xs) es = leaves xs ++ es := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [inlines,write,inline_eq,inlines_eq,leaves,List.append_assoc]
  termination_by sizeOf xs
end

mutual
  private theorem children_eq (t : Surface.Tree) (es : List Edge) :
      (true,TreeCodec.blockKind t) :: write (children t) ((false,TreeCodec.blockKind t)::es) =
      branch t ++ es := by
    cases t with
    | quote ts => simp [TreeCodec.blockKind,children,branch,surround,forest_eq ts]
    | list _ _ ts => simp [TreeCodec.blockKind,children,branch,surround,entries_eq ts]
    | _ => simp [TreeCodec.blockKind,children,write,branch,surround,inlines_eq]
  termination_by sizeOf t
  theorem forest_eq (ts : List Surface.Tree) (es : List Edge) :
      write (forest ts) es = outline ts ++ es := by
    cases ts with
    | nil => rfl
    | cons t ts => rw [forest,write,children_eq,forest_eq,outline,List.append_assoc]
  termination_by sizeOf ts
  private theorem entries_eq (ts : List (List Surface.Tree)) (es : List Edge) :
      write (entries ts) es = items ts ++ es := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [entries,items,write,forest_eq t,entries_eq ts,surround]
  termination_by sizeOf ts
end

theorem recover (ts : List Surface.Tree) : decode (outline ts) = some (forest ts) := by
  simpa only [forest_eq,List.append_nil] using roundtrip (forest ts)

def read (w : Shape) : Option Forest :=
  if w.all live then decode (w.flatMap edges) else none

theorem read_shape (xs : Chars) :
    read (shape xs) = some (forest (Surface.parse (String.mk xs)).trees) ↔ Packed xs := by
  rw [read,shape_edges,← shape_live]
  cases h : (shape xs).all live <;> simp [recover]

end CM.Sync.Skeleton
