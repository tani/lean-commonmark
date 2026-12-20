import CM.Sync.Trace

/-!
# Exact grammar for packed tree outlines

A position between two edges expects a sequence of blocks, inlines, list
items, or no children at all. An opening changes from a sibling category
to a child category. Its close makes the opposite change. This local test
can be combined with typed balance in a single indexed grammar.

The converse constructs actual surface trees. Lexical fields are arbitrary,
as the outline forgets them. Definitions live on a different track.
-/
namespace CM.Sync.Outline
open Surface IG CIG.Tracks

def valid (es : List Edge) : Prop := ∃ ts : List Surface.Tree, Surface.outline ts = es

inductive Category where
  | blocks | spans | entries | empty
  deriving DecidableEq, Repr

def family : Kind → Category
  | .para | .heading | .codeBlock | .htmlBlock | .thematic | .quote
  | .bulletList | .orderedList => .blocks
  | .item => .entries
  | .definition => .empty
  | _ => .spans

def children : Kind → Category
  | .para | .heading | .emph | .strong | .link | .reference | .image | .refImage => .spans
  | .quote | .item => .blocks
  | .bulletList | .orderedList => .entries
  | _ => .empty

/-- Scan from right to left. An unmatched definition opening always fails,
so no definition edge can occur in an accepted balanced word. -/
def step : Edge → Option Category → Option Category
  | (true,k), q => if k ≠ .definition ∧ q = some (children k) then some (family k) else none
  | (false,k), q => if q = some (family k) then some (children k) else none

def fits (c : Category) (es : List Edge) := es.foldr step (some c) = some c

private theorem append {c : Category} {xs ys : List Edge}
    (a : fits c xs) (b : fits c ys) : fits c (xs ++ ys) := by
  unfold fits at *
  rw [List.foldr_append,b,a]

private theorem wrap (k : Kind) {xs : List Edge} (ok : k ≠ .definition)
    (h : fits (children k) xs) : fits (family k) (surround k xs) := by
  unfold fits at *
  simp only [surround,List.foldr_append,List.foldr_cons,List.foldr_nil,step,
    ↓reduceIte,h,and_true,if_pos ok]

mutual
  private theorem leaf_fits (x : Surface.Inline) : fits .spans (Surface.leaf x) := by
    cases x with
    | text s =>
      rw [Surface.leaf,textKind]
      split
      · exact wrap .stray (by decide) rfl
      · exact wrap .text (by decide) rfl
    | raw _ => rw [Surface.leaf]; exact wrap .raw (by decide) rfl
    | code _ => rw [Surface.leaf]; exact wrap .code (by decide) rfl
    | softBreak => rw [Surface.leaf]; exact wrap .softBreak (by decide) rfl
    | hardBreak => rw [Surface.leaf]; exact wrap .hardBreak (by decide) rfl
    | emph xs => rw [Surface.leaf]; exact wrap .emph (by decide) (leaves_fit xs)
    | strong xs => rw [Surface.leaf]; exact wrap .strong (by decide) (leaves_fit xs)
    | link d xs =>
      rw [Surface.leaf]
      cases d with
      | direct _ => exact wrap .link (by decide) (leaves_fit xs)
      | reference _ => exact wrap .reference (by decide) (leaves_fit xs)
    | image d xs =>
      rw [Surface.leaf]
      cases d with
      | direct _ => exact wrap .image (by decide) (leaves_fit xs)
      | reference _ => exact wrap .refImage (by decide) (leaves_fit xs)

  private theorem leaves_fit (xs : List Surface.Inline) : fits .spans (Surface.leaves xs) := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [Surface.leaves]
      exact append (leaf_fits x) (leaves_fit xs)
end

mutual
  private theorem branch_fits (t : Surface.Tree) : fits .blocks (Surface.branch t) := by
    cases t with
    | para xs => rw [Surface.branch]; exact wrap .para (by decide) (leaves_fit xs)
    | heading _ xs => rw [Surface.branch]; exact wrap .heading (by decide) (leaves_fit xs)
    | raw _ => rw [Surface.branch]; exact wrap .htmlBlock (by decide) rfl
    | code _ _ => rw [Surface.branch]; exact wrap .codeBlock (by decide) rfl
    | thematic => rw [Surface.branch]; exact wrap .thematic (by decide) rfl
    | quote ts => rw [Surface.branch]; exact wrap .quote (by decide) (outline_fits ts)
    | list n _ ts =>
      rw [Surface.branch]
      split
      · exact wrap .orderedList (by decide) (items_fit ts)
      · exact wrap .bulletList (by decide) (items_fit ts)

  theorem outline_fits (ts : List Surface.Tree) : fits .blocks (Surface.outline ts) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [Surface.outline]
      exact append (branch_fits t) (outline_fits ts)

  private theorem items_fit (ts : List (List Surface.Tree)) : fits .entries (Surface.items ts) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [Surface.items]
      exact append (wrap .item (by decide) (outline_fits t)) (items_fit ts)
end

private def shape : Category → List Edge → Prop
  | .blocks, es => valid es
  | .spans, es => ∃ xs, Surface.leaves xs = es
  | .entries, es => ∃ xs, Surface.items xs = es
  | .empty, es => [] = es

private theorem empty_shape (c : Category) : shape c [] := by
  cases c with
  | empty => rfl
  | _ => exact ⟨[],rfl⟩

private theorem prepend (k : Kind) (ok : k ≠ .definition) {body tail : List Edge} :
    shape (children k) body → shape (family k) tail →
    shape (family k) (surround k body ++ tail) := by
  cases k <;> simp only [family,children,shape,valid]
  case definition => contradiction
  case para =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.para xs :: ts,by rw [Surface.outline,Surface.branch]⟩
  case heading =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.heading 1 xs :: ts,by rw [Surface.outline,Surface.branch]⟩
  case codeBlock =>
    rintro rfl ⟨ts,rfl⟩
    exact ⟨.code "" "" :: ts,by rw [Surface.outline,Surface.branch]⟩
  case thematic =>
    rintro rfl ⟨ts,rfl⟩
    exact ⟨.thematic :: ts,by rw [Surface.outline,Surface.branch]⟩
  case htmlBlock =>
    rintro rfl ⟨ts,rfl⟩
    exact ⟨.raw "" :: ts,by rw [Surface.outline,Surface.branch]⟩
  case quote =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.quote xs :: ts,by rw [Surface.outline,Surface.branch]⟩
  case bulletList =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.list none false xs :: ts,by rw [Surface.outline,Surface.branch]; rfl⟩
  case orderedList =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.list (some 1) false xs :: ts,by rw [Surface.outline,Surface.branch]; rfl⟩
  case item =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨xs :: ts,by rw [Surface.items]⟩
  case text =>
    rintro rfl ⟨xs,rfl⟩
    exact ⟨.text "a" :: xs,by rw [Surface.leaves,Surface.leaf]; rfl⟩
  case stray =>
    rintro rfl ⟨xs,rfl⟩
    exact ⟨.text "*" :: xs,by rw [Surface.leaves,Surface.leaf]; rfl⟩
  case code =>
    rintro rfl ⟨xs,rfl⟩
    exact ⟨.code "" :: xs,by rw [Surface.leaves,Surface.leaf]⟩
  case raw =>
    rintro rfl ⟨xs,rfl⟩
    exact ⟨.raw "" :: xs,by rw [Surface.leaves,Surface.leaf]⟩
  case softBreak =>
    rintro rfl ⟨xs,rfl⟩
    exact ⟨.softBreak :: xs,by rw [Surface.leaves,Surface.leaf]⟩
  case hardBreak =>
    rintro rfl ⟨xs,rfl⟩
    exact ⟨.hardBreak :: xs,by rw [Surface.leaves,Surface.leaf]⟩
  case emph =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.emph xs :: ts,by rw [Surface.leaves,Surface.leaf]⟩
  case strong =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.strong xs :: ts,by rw [Surface.leaves,Surface.leaf]⟩
  case link =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.link (.direct default) xs :: ts,by rw [Surface.leaves,Surface.leaf]; rfl⟩
  case reference =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.link (.reference "") xs :: ts,by rw [Surface.leaves,Surface.leaf]; rfl⟩
  case image =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.image (.direct default) xs :: ts,by rw [Surface.leaves,Surface.leaf]; rfl⟩
  case refImage =>
    rintro ⟨xs,rfl⟩ ⟨ts,rfl⟩
    exact ⟨.image (.reference "") xs :: ts,by rw [Surface.leaves,Surface.leaf]; rfl⟩


/-- A suffix contains the remaining siblings of the current node, its
parent's closing edge, and the remaining siblings of that parent, until
the root is reached. The stack records exactly those parents. -/
private def pending : List Kind → Category → List Edge → Prop
  | [], c, es => c = .blocks ∧ shape c es
  | k :: s, c, es => c = children k ∧ ∃ xs ys, shape c xs ∧
      pending s (family k) ys ∧ es = xs ++ (false,k) :: ys

private theorem plug (k : Kind) (ok : k ≠ .definition) {s : List Kind} {xs ys : List Edge}
    (body : shape (children k) xs) (tail : pending s (family k) ys) :
    pending s (family k) (surround k xs ++ ys) := by
  cases s with
  | nil => exact ⟨tail.1,prepend k ok body tail.2⟩
  | cons a s =>
    obtain ⟨c,u,v,hu,hv,rfl⟩ := tail
    exact ⟨c,_,_,prepend k ok body hu,hv,(List.append_assoc _ _ _).symm⟩

private theorem reconstruct (es : List Edge) (s : List Kind) (c : Category)
    (balance : matchTree s es = true) (localOK : es.foldr step (some .blocks) = some c) :
    pending s c es := by
  induction es generalizing s c with
  | nil =>
    cases s with
    | nil =>
      simp only [List.foldr_nil,Option.some.injEq] at localOK
      exact ⟨localOK.symm,empty_shape c⟩
    | cons => contradiction
  | cons a es ih =>
    rcases a with ⟨_|_,k⟩
    · cases s with
      | nil => contradiction
      | cons h s =>
        rw [matchTree] at balance
        split at balance
        · rename_i eq
          subst h
          rw [List.foldr_cons,step] at localOK
          split at localOK
          · rename_i suffix
            cases localOK
            exact ⟨rfl,[],es,empty_shape _,ih s _ balance suffix,rfl⟩
          · contradiction
        · contradiction
    · rw [matchTree] at balance
      rw [List.foldr_cons,step] at localOK
      split at localOK
      · rename_i both
        cases localOK
        obtain ⟨_,body,tail,hb,ht,rfl⟩ := ih (k :: s) _ balance both.2
        simpa only [surround,List.cons_append,List.append_assoc,List.singleton_append]
          using plug k both.1 hb ht
      · contradiction

theorem valid_iff (es : List Edge) :
    valid es ↔ matchTree [] es = true ∧ fits .blocks es := by
  constructor
  · rintro ⟨ts,rfl⟩
    exact ⟨by simpa using CIG.Tracks.blocks ts [] [],outline_fits ts⟩
  · exact fun ⟨balance,localOK⟩ => (reconstruct es [] .blocks balance localOK).2

variable {A : Type}

def machine (events : A → List Edge) : Look.DFA (Option Category) A where
  states := [none,some .blocks,some .spans,some .entries,some .empty]
  all := by
    intro q
    cases q with
    | none => decide
    | some c => cases c <;> decide
  step a q := (events a).foldr step q
  eof := some .blocks

def probe (events : A → List Edge) : Probe A Bool :=
  Probe.dfa (machine events) (fun q => decide (q = some .blocks))

theorem probe_iff (events : A → List Edge) (w : List A) :
    (probe events).run w = true ↔ fits .blocks (w.flatMap events) := by
  have run : (machine events).run w = (w.flatMap events).foldr step (some .blocks) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [Look.DFA.run_cons,ih,List.flatMap_cons,List.foldr_append]
      rfl
  change decide ((machine events).run w = some .blocks) = true ↔ _
  rw [decide_eq_true_eq,run]
  rfl

/-- Any fixed packet map, including variable-length and empty packets,
gives one ordinary indexed language of abstract surface outlines. -/
theorem indexed (d : PEG.Finite.Domain A) (f : A → List Surface.Edge) :
    IG.Indexed (fun w => valid (w.flatMap f)) := by
  simpa only [valid_iff,probe_iff] using (Trace.tree_indexed d f).filter (probe f)

end CM.Sync.Outline
