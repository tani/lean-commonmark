import CM.Whole.Code

/-!
# Independent decoder for the source and syntax tape

The readers for nested fields take an upper bound on the number of
remaining events. Each descent consumes a tag, so the actual tape length
suffices. The decoder never calls the Markdown parser or looks up a
reference target. The wire format carries the complete resolved tree.
-/
namespace CM.Whole
open Event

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

mutual
  def one : Nat → Field Inline
    | _+1, tag .text :: w => apply .text (text w [])
    | _+1, tag .monospace :: w => apply .code (text w [])
    | _+1, tag .inlineHtml :: w => apply .raw (text w [])
    | _+1, tag .softBreak :: w => some (.softBreak,w)
    | _+1, tag .hardBreak :: w => some (.hardBreak,w)
    | n+1, tag .emph :: w => apply .emph (many n w)
    | n+1, tag .strong :: w => apply .strong (many n w)
    | n+1, tag .link :: w => both .link target (many n) w
    | n+1, tag .image :: w => both .image target (many n) w
    | _,_ => none

  def many : Nat → Field (List Inline)
    | _+1, tag .spansEnd :: w => some ([],w)
    | n+1, tag .span :: w => both List.cons (one n) (many n) w
    | _,_ => none
end

def tight : Field Bool
  | tag .tight :: w => some (true,w)
  | tag .loose :: w => some (false,w)
  | _ => none

mutual
  def node : Nat → Field Tree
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

  def forest : Nat → Field Document
    | _+1, tag .treesEnd :: w => some ([],w)
    | n+1, tag .tree :: w => both List.cons (node n) (forest n) w
    | _,_ => none

  def batch : Nat → Field (List Document)
    | _+1, tag .itemsEnd :: w => some ([],w)
    | n+1, tag .item :: w => both List.cons (forest n) (batch n) w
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

theorem target_eq (t : Target) (w : Tape) : target (destination t ++ w) = some (t,w) := by
  simp [destination,target,text_eq]

mutual
  theorem one_eq (x : Inline) (w : Tape) (k : Nat) (h : (leaf x).length ≤ k) :
      one k (leaf x ++ w) = some (x,w) := by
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
        simp [leaf,one,e,both,target_eq]
  termination_by k
  decreasing_by all_goals omega

  theorem many_eq (xs : List Inline) (w : Tape) (k : Nat) (h : (spans xs).length ≤ k) :
      many k (spans xs ++ w) = some (xs,w) := by
    cases k with
    | zero => cases xs <;> simp [spans] at h
    | succ k =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp [spans] at h
        have ex := one_eq x (spans xs ++ w) k (by omega)
        have es := many_eq xs w k (by omega)
        simp [spans,many,both,ex,es]
  termination_by k
  decreasing_by all_goals omega
end

mutual
  theorem node_eq (x : Tree) (w : Tape) (k : Nat) (h : (block x).length ≤ k) :
      node k (block x ++ w) = some (x,w) := by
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

  theorem forest_eq (xs : Document) (w : Tape) (k : Nat) (h : (blocks xs).length ≤ k) :
      forest k (blocks xs ++ w) = some (xs,w) := by
    cases k with
    | zero => cases xs <;> simp [blocks] at h
    | succ k =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp [blocks] at h
        have ex := node_eq x (blocks xs ++ w) k (by omega)
        have es := forest_eq xs w k (by omega)
        simp [blocks,forest,both,ex,es]
  termination_by k
  decreasing_by all_goals omega

  theorem batch_eq (xs : List Document) (w : Tape) (k : Nat) (h : (items xs).length ≤ k) :
      batch k (items xs ++ w) = some (xs,w) := by
    cases k with
    | zero => cases xs <;> simp [items] at h
    | succ k =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp [items] at h
        have ex := forest_eq x (items xs ++ w) k (by omega)
        have es := batch_eq xs w k (by omega)
        simp [items,batch,both,ex,es]
  termination_by k
  decreasing_by all_goals omega
end

end Read
/-- The syntax channel erases all source letters. -/
def syntaxTape (w : Word) : Tape := w.filterMap Sum.getRight?

theorem syntaxTape_eq (xs : Chars) (d : Document) :
    syntaxTape (encode xs d) = tag .doc :: blocks d := by
  have left (u : Chars) :
      (u.map (Sum.inl : Char → Sym)).filterMap Sum.getRight? = [] := by
    induction u <;> simp_all
  have right (w : Tape) :
      (w.map (Sum.inr : Event → Sym)).filterMap Sum.getRight? = w := by
    induction w <;> simp_all
  rw [syntaxTape,encode,List.filterMap_append,left,right,List.nil_append]

/-- The closing equality check rejects noncanonical input including
a source/syntax interleaving. No parser is used to validate syntax. -/
def decode (w : Word) : Option (Chars × Document) := do
  let xs := w.filterMap sourceLetter
  let tag .doc :: t := syntaxTape w | none
  let (d,[]) ← Read.forest t.length t | none
  guard (decide (encode xs d = w))
  return (xs,d)

theorem decode_encode (xs : Chars) (d : Document) :
    decode (encode xs d) = some (xs,d) := by
  have h : Read.forest (blocks d).length (blocks d) = some (d,[]) := by
    simpa only [List.append_nil] using
      Read.forest_eq d [] (blocks d).length (Nat.le_refl _)
  simp [decode,project,syntaxTape_eq,h,guard]

theorem decode_iff (w : Word) (xs : Chars) (d : Document) :
    decode w = some (xs,d) ↔ w = encode xs d := by
  refine ⟨?_,fun h => h.symm ▸ decode_encode xs d⟩
  unfold decode
  cases syntaxTape w with
  | nil => intro h; contradiction
  | cons a t =>
    cases a with
    | glyph c => intro h; contradiction
    | tag f =>
      cases f <;> try (intro h; contradiction)
      simp only [Option.bind_eq_bind,Option.bind_eq_some,Prod.exists]
      rintro ⟨e,z,_,h⟩
      cases z with
      | cons x xs => contradiction
      | nil =>
        by_cases he : encode (w.filterMap sourceLetter) e = w
        · simp [guard,he] at h
          rw [← h.1,← h.2]
          exact he.symm
        · simp [guard,he] at h; contradiction

end CM.Whole
