import CM.Surface.Outline
import CM.Whole.Lossless

/-!
# Independent finite-alphabet codec for the unresolved syntax
This is an auxiliary syntax stream. The decoder uses only symbols in this
stream. It does not parse Markdown or consult its source. A binding contains
a normalized key from the finite domain of CommonMark reference labels.
Field terminators are disjoint from the glyphs, including NUL. List starts
and number fields use bijective binary as in CM.Whole.Code. The writer
prepends to a continuation so a large subtree is visited only once.
-/
namespace CM.Sync.TreeCodec

inductive Symbol where
  | tag (t : Whole.Tag)
  | glyph (c : Char)
  | binding (k : ExtRefs.Key)
  | edge (e : Surface.Edge)
  deriving DecidableEq, Repr, Inhabited

open Symbol
abbrev Tape := List Symbol
abbrev Forest := List Surface.Tree

noncomputable def alphabet : Tape :=
  ([true,false].flatMap (fun b => Surface.kinds.map (fun k => edge (b,k)))) ++
  (Whole.tags.map tag ++ IG.Classes.chars.map glyph ++ ExtRefs.keys.map binding)

theorem mem_alphabet (a : Symbol) : a ∈ alphabet := by
  apply List.mem_append.mpr
  cases a with
  | edge e =>
    obtain ⟨b,k⟩ := e
    have hb : b ∈ [true,false] := by cases b <;> decide
    have hk : k ∈ Surface.kinds := by cases k <;> decide
    exact .inl (List.mem_flatMap.mpr ⟨_,hb,List.mem_map.mpr ⟨_,hk,rfl⟩⟩)
  | tag t =>
    have h : t ∈ Whole.tags := by cases t <;> decide
    exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  | glyph c => exact .inr (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (IG.Classes.mem_chars c))))
  | binding k => exact .inr (List.mem_append_right _ (List.mem_map_of_mem (ExtRefs.mem_keys k)))

def string (s : String) : Tape := s.toList.map glyph ++ [tag .stop]

def number : Nat → Tape
  | 0 => [tag .stop]
  | n+1 => (if n % 2 = 0 then tag .bit0 else tag .bit1) :: number (n/2)
termination_by n => n
decreasing_by omega

def initial : Option Nat → Tape
  | none => [tag .absent]
  | some n => tag .present :: number n

def targetFields (d : Target) : Tape := string d.url ++ string d.title

def destination : Surface.Destination → Tape
  | .direct d => tag .present :: targetFields d
  | .reference k => tag .absent :: string k

def spanKind : Surface.Inline → Surface.Kind
  | .text s => Surface.textKind s
  | .code _ => .code
  | .raw _ => .raw
  | .softBreak => .softBreak
  | .hardBreak => .hardBreak
  | .emph _ => .emph
  | .strong _ => .strong
  | .link d _ => Surface.destKind false d
  | .image d _ => Surface.destKind true d

def blockKind : Surface.Tree → Surface.Kind
  | .para _ => .para
  | .heading .. => .heading
  | .thematic => .thematic
  | .code .. => .codeBlock
  | .raw _ => .htmlBlock
  | .quote _ => .quote
  | .list x .. => if x.isSome then .orderedList else .bulletList

mutual
  def leaf : Surface.Inline → Tape → Tape
    | .text s, w => tag .text :: (string s ++ w)
    | .code s, w => tag .monospace :: (string s ++ w)
    | .raw s, w => tag .inlineHtml :: (string s ++ w)
    | .softBreak, w => tag .softBreak :: w
    | .hardBreak, w => tag .hardBreak :: w
    | .emph xs, w => tag .emph :: spans xs w
    | .strong xs, w => tag .strong :: spans xs w
    | .link d xs, w => tag .link :: (destination d ++ spans xs w)
    | .image d xs, w => tag .image :: (destination d ++ spans xs w)

  def spans : List Surface.Inline → Tape → Tape
    | [], w => tag .spansEnd :: w
    | x :: xs, w => edge (true,spanKind x) :: leaf x (edge (false,spanKind x) :: spans xs w)
end

mutual
  def block : Surface.Tree → Tape → Tape
    | .para xs, w => tag .para :: spans xs w
    | .heading n xs, w => tag .heading :: (number n ++ spans xs w)
    | .thematic, w => tag .thematic :: w
    | .code i s, w => tag .code :: (string i ++ (string s ++ w))
    | .raw s, w => tag .raw :: (string s ++ w)
    | .quote xs, w => tag .quote :: blocks xs w
    | .list x t xs, w => tag .list :: (if t then tag .tight else tag .loose) ::
        (initial x ++ items xs w)

  def blocks : Forest → Tape → Tape
    | [], w => tag .treesEnd :: w
    | x :: xs, w => edge (true,blockKind x) :: block x (edge (false,blockKind x) :: blocks xs w)

  def items : List Forest → Tape → Tape
    | [], w => tag .itemsEnd :: w
    | x :: xs, w => edge (true,.item) :: blocks x (edge (false,.item) :: items xs w)
end

def definitions : Whole.References.Tape → Tape → Tape
  | [], w => tag .doc :: w
  | (k,v)::ds, w => binding k :: (targetFields v ++ definitions ds w)

def encode (d : Surface.Document) : Tape :=
  match d.definitions, d.trees with
  | [], [] => []
  | ds, ts => definitions ds (blocks ts [])

theorem encode_empty : encode ⟨[],[]⟩ = [] := rfl

namespace Read

abbrev Field (α : Type) := Tape → Option (α × Tape)

def text : Tape → Chars → Option (String × Tape)
  | tag .stop :: w, acc => some (String.mk acc.reverse,w)
  | glyph c :: w, acc => text w (c :: acc)
  | _, _ => none

def num : Field Nat
  | tag .stop :: w => some (0,w)
  | tag .bit0 :: w => do
    let (n,z) ← num w
    return (2*n+1,z)
  | tag .bit1 :: w => do
    let (n,z) ← num w
    return (2*n+2,z)
  | _ => none

def start : Field (Option Nat)
  | tag .absent :: w => some (none,w)
  | tag .present :: w => do
    let (n,z) ← num w
    return (some n,z)
  | _ => none

def target (w : Tape) : Option (Target × Tape) := do
  let (url,w) ← text w []
  let (title,w) ← text w []
  return (⟨url,title⟩,w)

def apply {α β : Type} (f : α → β) (out : Option (α × Tape)) :
    Option (β × Tape) := out.map (fun p => (f p.1,p.2))

def both {α β γ : Type} (f : α → β → γ) (a : Field α) (b : Field β) (w : Tape) :
    Option (γ × Tape) := do
  let (x,w) ← a w
  let (y,z) ← b w
  return (f x y,z)

def dest : Field Surface.Destination
  | tag .present :: w => apply .direct (target w)
  | tag .absent :: w => apply .reference (text w [])
  | _ => none

def closed {α : Type} (f : Field α) : Field α
  | edge (false,_) :: w => f w
  | _ => none

mutual
  def one : Nat → Field Surface.Inline
    | _+1, tag .text :: w => apply .text (text w [])
    | _+1, tag .monospace :: w => apply .code (text w [])
    | _+1, tag .inlineHtml :: w => apply .raw (text w [])
    | _+1, tag .softBreak :: w => some (.softBreak,w)
    | _+1, tag .hardBreak :: w => some (.hardBreak,w)
    | n+1, tag .emph :: w => apply .emph (many n w)
    | n+1, tag .strong :: w => apply .strong (many n w)
    | n+1, tag .link :: w => both .link dest (many n) w
    | n+1, tag .image :: w => both .image dest (many n) w
    | _,_ => none

  def many : Nat → Field (List Surface.Inline)
    | _+1, tag .spansEnd :: w => some ([],w)
    | n+1, edge (true,_) :: w => both List.cons (one n) (closed (many n)) w
    | _,_ => none
end

def tight : Field Bool
  | tag .tight :: w => some (true,w)
  | tag .loose :: w => some (false,w)
  | _ => none

mutual
  def node : Nat → Field Surface.Tree
    | n+1, tag .para :: w => apply .para (many n w)
    | n+1, tag .heading :: w => both .heading num (many n) w
    | _+1, tag .thematic :: w => some (.thematic,w)
    | _+1, tag .code :: w => both .code (text · []) (text · []) w
    | _+1, tag .raw :: w => apply .raw (text w [])
    | n+1, tag .quote :: w => apply .quote (forest n w)
    | n+1, tag .list :: w => do
      let (t,w) ← tight w
      both (fun start xs => .list start t xs) start (batch n) w
    | _,_ => none

  def forest : Nat → Field Forest
    | _+1, tag .treesEnd :: w => some ([],w)
    | n+1, edge (true,_) :: w => both List.cons (node n) (closed (forest n)) w
    | _,_ => none

  def batch : Nat → Field (List Forest)
    | _+1, tag .itemsEnd :: w => some ([],w)
    | n+1, edge (true,_) :: w => both List.cons (forest n) (closed (batch n)) w
    | _,_ => none
end

private theorem text_aux (cs acc : Chars) (w : Tape) :
    text (cs.map glyph ++ tag .stop :: w) acc = some (String.mk (acc.reverse ++ cs),w) := by
  induction cs generalizing acc with
  | nil => simp [text]
  | cons c cs ih => simp [text,ih]

theorem text_eq (s : String) (w : Tape) : text (string s ++ w) [] = some (s,w) := by
  cases s; simp [string,text_aux]

theorem num_eq (k : Nat) (w : Tape) : num (number k ++ w) = some (k,w) := by
  cases k with
  | zero => rw [number]; rfl
  | succ n =>
    rw [number]
    split <;> simp [num,num_eq (n/2) w] <;> omega
termination_by k
decreasing_by all_goals omega

theorem start_eq (x : Option Nat) (w : Tape) : start (initial x ++ w) = some (x,w) := by
  cases x <;> simp [initial,start,num_eq]

theorem target_eq (t : Target) (w : Tape) : target (targetFields t ++ w) = some (t,w) := by
  simp [targetFields,target,text_eq]


theorem dest_eq (d : Surface.Destination) (w : Tape) : dest (destination d ++ w) = some (d,w) := by
  cases d <;> simp [destination,dest,apply,target_eq,text_eq]

/- The caller's unread suffix lies inside the allocated depth budget. -/
mutual
  theorem leaf_len (x : Surface.Inline) (w : Tape) : w.length ≤ (leaf x w).length := by
    cases x with
    | text _ | code _ | raw _ | softBreak | hardBreak => simp [leaf] <;> omega
    | emph xs | strong xs | link _ xs | image _ xs =>
      have := spans_len xs w; simp [leaf]; omega

  theorem spans_len (xs : List Surface.Inline) (w : Tape) : w.length ≤ (spans xs w).length := by
    cases xs with
    | nil => simp [spans]
    | cons x xs =>
      have := leaf_len x (edge (false,spanKind x) :: spans xs w)
      simp only [List.length_cons] at this
      have := spans_len xs w
      simp [spans]; omega
end

mutual
  theorem block_len (x : Surface.Tree) (w : Tape) : w.length ≤ (block x w).length := by
    cases x with
    | para xs | heading _ xs => have := spans_len xs w; simp [block]; omega
    | thematic | code _ _ | raw _ => simp [block] <;> omega
    | quote xs => have := blocks_len xs w; simp [block]; omega
    | list _ _ xs => have := items_len xs w; simp [block]; omega

  theorem blocks_len (xs : Forest) (w : Tape) : w.length ≤ (blocks xs w).length := by
    cases xs with
    | nil => simp [blocks]
    | cons x xs =>
      have := block_len x (edge (false,blockKind x) :: blocks xs w)
      simp only [List.length_cons] at this
      have := blocks_len xs w
      simp [blocks]; omega

  theorem items_len (xs : List Forest) (w : Tape) : w.length ≤ (items xs w).length := by
    cases xs with
    | nil => simp [items]
    | cons x xs =>
      have := blocks_len x (edge (false,.item) :: items xs w)
      simp only [List.length_cons] at this
      have := items_len xs w
      simp [items]; omega
end

mutual
  theorem one_eq (x : Surface.Inline) (w : Tape) (k : Nat) (h : (leaf x w).length ≤ k) :
      one k (leaf x w) = some (x,w) := by
    cases k with
    | zero => cases x <;> simp [leaf] at h
    | succ k =>
      cases x with
      | text s | code s | raw s => simp [leaf,one,text_eq,apply]
      | softBreak | hardBreak => rfl
      | emph xs | strong xs =>
        have e := many_eq xs w k (by simp [leaf] at h; omega)
        simp [leaf,one,e,apply]
      | link t xs | image t xs =>
        have e := many_eq xs w k (by simp [leaf] at h; omega)
        simp [leaf,one,e,both,dest_eq]
  termination_by k
  decreasing_by all_goals omega

  theorem many_eq (xs : List Surface.Inline) (w : Tape) (k : Nat) (h : (spans xs w).length ≤ k) :
      many k (spans xs w) = some (xs,w) := by
    cases k with
    | zero => cases xs <;> simp [spans] at h
    | succ k =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp [spans] at h
        have := leaf_len x (edge (false,spanKind x) :: spans xs w)
        simp only [List.length_cons] at this
        have ex := one_eq x (edge (false,spanKind x) :: spans xs w) k (by omega)
        have es := many_eq xs w k (by omega)
        simp [spans,many,both,ex,es,closed]
  termination_by k
  decreasing_by all_goals omega
end

mutual
  theorem node_eq (x : Surface.Tree) (w : Tape) (k : Nat) (h : (block x w).length ≤ k) :
      node k (block x w) = some (x,w) := by
    cases k with
    | zero => cases x <;> simp [block] at h
    | succ k =>
      cases x with
      | para xs =>
        have e := many_eq xs w k (by simp [block] at h; omega)
        simp [block,node,e,apply]
      | heading n xs =>
        have e := many_eq xs w k (by simp [block] at h; omega)
        simp [block,node,e,both,num_eq]
      | thematic => rfl
      | code i s => simp [block,node,both,text_eq]
      | raw s => simp [block,node,apply,text_eq]
      | quote xs =>
        have e := forest_eq xs w k (by simp [block] at h; omega)
        simp [block,node,e,apply]
      | list opt t xs =>
        have e := batch_eq xs w k (by simp [block] at h; omega)
        cases t <;> simp [block,node,tight,both,start_eq,e]
  termination_by k
  decreasing_by all_goals omega

  theorem forest_eq (xs : Forest) (w : Tape) (k : Nat) (h : (blocks xs w).length ≤ k) :
      forest k (blocks xs w) = some (xs,w) := by
    cases k with
    | zero => cases xs <;> simp [blocks] at h
    | succ k =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp [blocks] at h
        have := block_len x (edge (false,blockKind x) :: blocks xs w)
        simp only [List.length_cons] at this
        have ex := node_eq x (edge (false,blockKind x) :: blocks xs w) k (by omega)
        have es := forest_eq xs w k (by omega)
        simp [blocks,forest,both,ex,es,closed]
  termination_by k
  decreasing_by all_goals omega

  theorem batch_eq (xs : List Forest) (w : Tape) (k : Nat) (h : (items xs w).length ≤ k) :
      batch k (items xs w) = some (xs,w) := by
    cases k with
    | zero => cases xs <;> simp [items] at h
    | succ k =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp [items] at h
        have := blocks_len x (edge (false,.item) :: items xs w)
        simp only [List.length_cons] at this
        have ex := forest_eq x (edge (false,.item) :: items xs w) k (by omega)
        have es := batch_eq xs w k (by omega)
        simp [items,batch,both,ex,es,closed]
  termination_by k
  decreasing_by all_goals omega
end


def document : Nat → Field Surface.Document
  | n+1, tag .doc :: w => apply (fun ts => ⟨[],ts⟩) (forest n w)
  | n+1, binding k :: w =>
    both (fun v d => ⟨(k,v)::d.definitions,d.trees⟩) target (document n) w
  | _,_ => none

theorem document_eq (ds : Whole.References.Tape) (ts : Forest) (w : Tape) (k : Nat)
    (h : (definitions ds (blocks ts w)).length ≤ k) :
    document k (definitions ds (blocks ts w)) = some (⟨ds,ts⟩,w) := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [definitions] at h
    | succ n =>
      have := forest_eq ts w n (by simp [definitions] at h; omega)
      simp [definitions,document,apply,this]
  | cons x ds ih =>
    obtain ⟨key,val⟩ := x
    cases k with
    | zero => simp [definitions] at h
    | succ n =>
      have := ih n (by simp [definitions] at h; omega)
      simp [definitions,document,both,target_eq,this]

end Read

/-- An empty tree and definition list use no symbol. Reject noncanonical
duplicates of that encoding and any malformed or unconsumed fields. -/
def decode (w : Tape) : Option Surface.Document :=
  match w with
  | [] => some ⟨[],[]⟩
  | _ :: _ => do
    let (d,[]) ← Read.document w.length w | none
    guard (decide (encode d = w))
    return d

private theorem document_ne_nil (ds : Whole.References.Tape) (ts : Forest) :
    definitions ds (blocks ts []) ≠ [] := by
  cases ds <;> simp [definitions]

private theorem decode_ne (d : Surface.Document) (h : encode d ≠ [])
    (e : encode d = definitions d.definitions (blocks d.trees [])) :
    decode (encode d) = some d := by
  have eq : Read.document (encode d).length (encode d) = some (d,[]) := by
    rw [e]; exact Read.document_eq _ _ _ _ (Nat.le_refl _)
  unfold decode
  split
  · contradiction
  · simp [eq,guard]

theorem roundtrip (d : Surface.Document) : decode (encode d) = some d := by
  obtain ⟨ds,ts⟩ := d
  cases ds <;> cases ts
  · rfl
  all_goals exact decode_ne _ (document_ne_nil _ _) rfl

theorem decode_iff (xs : Tape) (d : Surface.Document) : decode xs = some d ↔ xs = encode d := by
  refine ⟨?_,fun h => h.symm ▸ roundtrip d⟩
  cases xs with
  | nil => intro h; cases h; rfl
  | cons x xs =>
    unfold decode
    simp only [Option.bind_eq_bind,Option.bind_eq_some,Prod.exists]
    rintro ⟨a,b,_,e⟩
    cases b with
    | cons => contradiction
    | nil =>
      by_cases q : encode a = x::xs
      · simp [guard,q] at e
        subst d; exact q.symm
      · simp [guard,q] at e; contradiction

end CM.Sync.TreeCodec
