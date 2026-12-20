import CM.Destination
import CM.Ext.Class
import CM.Ext.Hom

/-!
# Bare link destinations in a finite indexed grammar

A marker separates the consumed span from the unconsumed suffix. A single
grammar emits both. The first suffix character is checked at the base pop,
which enforces the stopping boundary without a host-language lookahead.
An opening parenthesis pushes one
mark, and a closing one pops it. An escape consumes two literal terminals.
A lone backslash enters a mode forbidding a punctuation character at the
next position, including a delimiter just beyond the end of the word.

The literal Unicode table is a proof witness. The parser still uses
`Lex.bare` and decodes the URL after identifying the source span.
-/

namespace CM.BareIG
open IG Lex

inductive Mode where
  | first | normal | noPunct
  deriving Repr, DecidableEq

inductive Sym where
  | start | scan (mode : Mode) | opening | tail
  deriving Repr, DecidableEq

inductive Flag where
  | base | mark
  deriving Repr, DecidableEq

abbrev Word := List (Option Char)
abbrev R := IG.Rule Sym Flag (Option Char)

def mark (w rest : Chars) : Word := w.map some ++ none :: rest.map some

def allow : Mode → Char → Bool
  | .first, c => c != '<'
  | .normal, _ => true
  | .noPunct, c => !asciiPunct c

def allowEnd : Mode → Bool → Bool
  | .first, _ => false
  | .normal, _ => true
  | .noPunct, nextPunct => !nextPunct

def afterChar (c : Char) : Mode :=
  if c = '\\' then .noPunct else .normal

def start : R := .push .start (.scan .first) .base
def push : R := .push .opening (.scan .normal) .mark
def finish : R := .copy .tail []
def more (c : Char) : R := .copy .tail [.inr (some c), .inl .tail]
def stop (m : Mode) : R := .pop (.scan m) .base [.inr none]
def delimiter (m : Mode) (c : Char) : R :=
  .pop (.scan m) .base [.inr none, .inr (some c), .inl .tail]
def left (m : Mode) : R := .copy (.scan m) [.inr (some '('), .inl .opening]
def right (m : Mode) : R := .pop (.scan m) .mark [.inr (some ')'), .inl (.scan .normal)]
def escaped (m : Mode) (c : Char) : R :=
  .copy (.scan m) [.inr (some '\\'), .inr (some c), .inl (.scan .normal)]
def literal (m : Mode) (c : Char) : R :=
  .copy (.scan m) [.inr (some c), .inl (.scan (afterChar c))]

private def modes : List Mode := [.first, .normal, .noPunct]
private def guarded (b : Bool) (r : R) := if b then [r] else []

noncomputable def grammar : Grammar Sym Flag (Option Char) where
  start := .start
  rules := start :: push :: finish :: (Classes.chars.map more ++ modes.flatMap fun m =>
    guarded (allowEnd m false) (stop m) ++
    ((Classes.chars.filter fun c => boundary [c] && allowEnd m (asciiPunct c)).map (delimiter m)) ++
    guarded (allow m '(') (left m) ++
    guarded (allow m ')') (right m) ++
    ((Classes.chars.filter fun c => allow m '\\' && asciiPunct c).map (escaped m)) ++
    ((Classes.chars.filter fun c =>
      allow m c && !controlOrSpace c && c != '(' && c != ')').map (literal m)))

private theorem erase_map (v : Chars) : (v.map some).flatMap Option.toList = v := by
  induction v with
  | nil => rfl
  | cons a as ih => exact congrArg (a :: ·) ih

private theorem mark_inj {u v r t} (e : mark u r = mark v t) : u = v ∧ r = t := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [mark, List.map_nil, List.nil_append, List.cons.injEq] at e
      refine ⟨rfl,?_⟩
      simpa only [erase_map] using congrArg (List.flatMap Option.toList) e.2
    | cons => simp [mark] at e
  | cons a as ih =>
    cases v with
    | nil => simp [mark] at e
    | cons b bs =>
      change some a :: mark as r = some b :: mark bs t at e
      obtain ⟨hab,e'⟩ := List.cons.inj e
      cases Option.some.inj hab
      obtain ⟨rfl,rfl⟩ := ih e'
      exact ⟨rfl,rfl⟩

private theorem all_modes (m : Mode) : m ∈ modes := by cases m <;> simp [modes]

private theorem mem_guarded (r s : R) (b : Bool) :
    r ∈ guarded b s ↔ b = true ∧ r = s := by cases b <;> simp [guarded]

private theorem mem_iff {r : R} :
    r ∈ grammar.rules ↔ r = start ∨ r = push ∨ r = finish ∨
      (∃ c, more c = r) ∨ ∃ m,
      (allowEnd m false = true ∧ r = stop m) ∨
      (∃ c, boundary [c] = true ∧ allowEnd m (asciiPunct c) = true ∧ delimiter m c = r) ∨
      (allow m '(' = true ∧ r = left m) ∨ (allow m ')' = true ∧ r = right m) ∨
      (∃ c, allow m '\\' = true ∧ asciiPunct c = true ∧ escaped m c = r) ∨
      (∃ c, allow m c = true ∧ controlOrSpace c = false ∧
        c ≠ '(' ∧ c ≠ ')' ∧ literal m c = r) := by
  simp only [grammar, List.mem_cons, List.mem_flatMap, all_modes, true_and,
    List.mem_append, mem_guarded, List.mem_map, List.mem_filter, Classes.mem_chars,
    Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, or_assoc, and_assoc]

private def valid (rest : Chars) : Mode → Chars → Prop
  | .first, w => w ≠ [] ∧ w.head? ≠ some '<'
  | .normal, _ => True
  | .noPunct, w => startsPunct (w ++ rest) = false

private theorem valid_cons {rest w : Chars} {c : Char} {m : Mode} :
    valid rest m (c :: w) ↔ allow m c = true := by
  cases m <;> simp [valid, allow, startsPunct]

private theorem valid_nil {rest : Chars} {m : Mode} :
    valid rest m [] ↔ allowEnd m (startsPunct rest) = true := by
  cases m <;> simp [valid, allowEnd]

private theorem valid_after {rest w : Chars} {c : Char} :
    valid rest (afterChar c) w ↔ (c = '\\' → startsPunct (w ++ rest) = false) := by
  by_cases h : c = '\\' <;> simp [afterChar, h, valid]

private def stack : Nat → List Flag
  | 0 => [.base]
  | d+1 => .mark :: stack d

private theorem single {g : Grammar Sym Flag (Option Char)} {x s w}
    (h : g.Derives x s w) : g.Expands s [.inl x] w := by
  simpa using Grammar.Expands.child h .nil

section
attribute [local simp] mem_iff start push finish more stop delimiter left right escaped literal

private theorem tail_complete (rest : Chars) :
    grammar.Derives .tail [] (rest.map some) := by
  induction rest with
  | nil => exact .copy (show finish ∈ grammar.rules by simp) .nil
  | cons c cs ih =>
    exact .copy (show more c ∈ grammar.rules by simp) (.terminal (single ih))

private theorem complete {rest d w} (h : Body rest d w) :
    ∀ m, valid rest m w → grammar.Derives (.scan m) (stack d) (mark w rest) := by
  induction h with
  | stop hb =>
    intro m hv
    have he := valid_nil.mp hv
    cases rest with
    | nil =>
      refine .pop (show stop m ∈ grammar.rules from ?_) (.terminal .nil)
      simpa [startsPunct] using he
    | cons c cs =>
      refine .pop (show delimiter m c ∈ grammar.rules from ?_)
        (.terminal (.terminal (single (tail_complete cs))))
      simp
      exact ⟨m,c,hb,he,rfl,rfl⟩
  | openParen _ ih =>
    intro m hv
    refine .copy (show left m ∈ grammar.rules from ?_)
      (.terminal (single (.push (mem_iff.mpr (.inr (.inl rfl))) (ih .normal trivial))))
    simp [valid_cons.mp hv]
  | closeParen _ ih =>
    intro m hv
    refine .pop (show right m ∈ grammar.rules from ?_) (.terminal (single (ih .normal trivial)))
    simp [valid_cons.mp hv]
  | @escape c _ _ hc _ ih =>
    intro m hv
    refine .copy (show escaped m c ∈ grammar.rules from ?_)
      (.terminal (.terminal (single (ih .normal trivial))))
    simp [valid_cons.mp hv, hc]
  | @text c _ _ hc hl hr hs _ ih =>
    intro m hv
    refine .copy (show literal m c ∈ grammar.rules from ?_)
      (.terminal (single (ih _ (valid_after.mpr hs))))
    simp
    exact ⟨m,c,valid_cons.mp hv,hc,hl,hr,rfl,rfl,rfl⟩

private def depth : List Flag → Nat
  | [] | .base :: _ => 0
  | .mark :: s => depth s + 1

private def reading (m : Mode) (d : Nat) (word : Word) : Prop :=
  ∃ w rest, word = mark w rest ∧ Body rest d w ∧ valid rest m w

private def meaning : Sym → Nat → Word → Prop
  | .start, _, word => reading .first 0 word
  | .scan m, d, word => reading m d word
  | .opening, d, word => reading .normal (d+1) word
  | .tail, _, word => ∃ rest : Chars, word = rest.map some

private def sequence (d : Nat) : Form Sym (Option Char) → Word → Prop
  | [], w => w = []
  | .inr c :: rhs, w => ∃ v, w = c :: v ∧ sequence d rhs v
  | .inl x :: rhs, w => ∃ u v, w = u ++ v ∧ meaning x d u ∧ sequence d rhs v

private theorem sound {x s w} (h : grammar.Derives x s w) : meaning x (depth s) w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s u _ => meaning x (depth s) u)
    (motive_2 := fun s rhs u _ => sequence (depth s) rhs u)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s u mem _ ih
    simp at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,c,rfl⟩ |
      ⟨m,⟨ha,rfl,rfl⟩ | ⟨ha,c,hc,rfl,rfl⟩ | ⟨c,ha,hc,hl,hr,rfl,rfl⟩⟩ <;>
      simp only [sequence, meaning, reading] at ih
    · subst u
      exact ⟨[],rfl⟩
    · obtain ⟨_,rfl,_,_,rfl,⟨cs,rfl⟩,rfl⟩ := ih
      rw [List.append_nil]
      exact ⟨c :: cs,rfl⟩
    · obtain ⟨_,rfl,_,_,rfl,⟨u,r,rfl,hd,_⟩,rfl⟩ := ih
      rw [List.append_nil]
      exact ⟨'(' :: u,r,rfl,.openParen hd,valid_cons.mpr ha⟩
    · obtain ⟨_,rfl,_,rfl,_,_,rfl,⟨u,r,rfl,hd,_⟩,rfl⟩ := ih
      rw [List.append_nil]
      exact ⟨'\\' :: c :: u,r,rfl,.escape hc hd,valid_cons.mpr ha⟩
    · obtain ⟨_,rfl,_,_,rfl,⟨u,r,rfl,hd,hv⟩,rfl⟩ := ih
      rw [List.append_nil]
      exact ⟨c :: u,r,rfl,.text hc hl hr (valid_after.mp hv) hd,valid_cons.mpr ha⟩
  · intro x y f s u mem _ ih
    simp at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ih
  · intro x f rhs s u mem _ ih
    simp at mem
    rcases mem with ⟨m,⟨hv,rfl,rfl,rfl⟩ | ⟨c,hb,hv,rfl,rfl,rfl⟩ | ⟨ha,rfl,rfl,rfl⟩⟩ <;>
      simp only [sequence, meaning, reading] at ih
    · obtain ⟨_,rfl,rfl⟩ := ih
      exact ⟨[],[],rfl,.stop rfl,valid_nil.mpr hv⟩
    · obtain ⟨_,rfl,_,rfl,_,_,rfl,⟨cs,rfl⟩,rfl⟩ := ih
      rw [List.append_nil]
      exact ⟨[],c :: cs,rfl,.stop hb,valid_nil.mpr hv⟩
    · obtain ⟨_,rfl,_,_,rfl,⟨u,r,rfl,hd,_⟩,rfl⟩ := ih
      rw [List.append_nil]
      exact ⟨')' :: u,r,rfl,.closeParen hd,valid_cons.mpr ha⟩
  · intro; rfl
  · intro _ _ _ _ _ ih; exact ⟨_,rfl,ih⟩
  · intro _ _ _ _ _ _ _ h₁ h₂; exact ⟨_,_,rfl,h₁,h₂⟩

end

/-- The finite grammar generates exactly the marked source strings. -/
theorem generates_iff (word : Word) :
    grammar.Generates word ↔
      ∃ w rest, word = mark w rest ∧ w ≠ [] ∧ w.head? ≠ some '<' ∧ Body rest 0 w := by
  constructor
  · intro h
    obtain ⟨u,r,eq,hd,hne,hl⟩ := sound h
    exact ⟨u,r,eq,hne,hl,hd⟩
  · rintro ⟨u,r,rfl,hne,hl,hd⟩
    exact .push (mem_iff.mpr (.inl rfl)) (complete hd .first ⟨hne,hl⟩)

theorem marked_iff (w rest : Chars) :
    grammar.Generates (mark w rest) ↔
      w ≠ [] ∧ w.head? ≠ some '<' ∧ Body rest 0 w := by
  rw [generates_iff]
  constructor
  · rintro ⟨u,r,eq,h⟩
    obtain ⟨rfl,rfl⟩ := mark_inj eq
    exact h
  · exact fun h => ⟨w,rest,rfl,h⟩

/-- Equivalence with the actual scanner, including its returned suffix.
Only unescaping is left as a semantic action on the resulting word. -/
theorem bare_iff (xs : Chars) (url : String) (rest : Chars) :
    Lex.bare xs = some (url,rest) ↔
      ∃ w, xs = w ++ rest ∧ grammar.Generates (mark w rest) ∧
        url = unescape (String.mk w) := by
  simp only [Lex.bare_iff, Lex.Bare, marked_iff, and_assoc]

/-- Erasing the delimiter marker gives an ordinary literal grammar on inputs. -/
noncomputable def domain := Hom.compile grammar Option.toList

private theorem erase (w rest : Chars) : (mark w rest).flatMap Option.toList = w ++ rest := by
  rw [mark, List.flatMap_append, erase_map]
  exact congrArg (w ++ ·) (erase_map rest)

theorem domain_iff (xs : Chars) :
    domain.Generates xs ↔ ∃ url rest, Lex.bare xs = some (url,rest) := by
  rw [domain, Hom.compile_iff]
  constructor
  · rintro ⟨word,hg,rfl⟩
    obtain ⟨w,r,rfl,h⟩ := (generates_iff word).mp hg
    exact ⟨_,r,(bare_iff ..).mpr ⟨w,erase w r,hg,rfl⟩⟩
  · rintro ⟨url,r,h⟩
    obtain ⟨w,rfl,hg,_⟩ := (bare_iff ..).mp h
    exact ⟨_,hg,erase w r⟩

end CM.BareIG
