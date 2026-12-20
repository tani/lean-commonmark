import CM.Ext.Runtime
import CM.InlineProof

/-!
# Indexed productions for the inline layer

The terminal projection retains one token per original character. The
attribute tape retains Unicode spelling, the reference environment, and
delimiter/bracket state. A guided leftmost derivation chooses the canonical
alternative. After the Aho checker accepts the complete projected input,
the selected productions are replayed with their original characters.

The index mechanism for code spans is independent of these attributes.
Both fences and every interior backtick run inherit the same width stack.
An interior run must be strictly shorter or strictly longer.
-/
namespace CM.SpanIG
open InlineGrammar

inductive Tok where
  | bs | tick | amp | lt | gt | star | under | bang | lb | rb | lp | rp
  | sp | tab | lf | semi | hash | alpha | digit | punct | other
  deriving Repr, DecidableEq, Hashable

def tokenize : Char → Tok
  | '\\' => .bs | '\x60' => .tick | '&' => .amp | '<' => .lt | '>' => .gt
  | '*' => .star | '_' => .under | '!' => .bang | '[' => .lb | ']' => .rb
  | '(' => .lp | ')' => .rp | ' ' => .sp | '\t' => .tab | '\n' => .lf
  | ';' => .semi | '#' => .hash
  | c => if c.isAlpha then .alpha else if c.isDigit then .digit
         else if asciiPunct c then .punct else .other

private def alphabet : List Tok := [
  .bs, .tick, .amp, .lt, .gt, .star, .under, .bang, .lb, .rb, .lp, .rp,
  .sp, .tab, .lf, .semi, .hash, .alpha, .digit, .punct, .other
]

inductive Kind where
  | escape | entity | code | auto | html | delim | image | link | close | br | text
  deriving Repr, DecidableEq, Hashable

def priority : List Kind :=
  [.escape,.entity,.code,.auto,.html,.delim,.image,.link,.close,.br,.text]

inductive Class where
  | any | asciiPunct | refChar | web | nonTick | hspace | textStart | regular
  | stars | underscores | spaces | ticks
  deriving Repr, DecidableEq, Hashable

private def classes : List Class := [
  .any, .asciiPunct, .refChar, .web, .nonTick, .hspace, .textStart, .regular,
  .stars, .underscores, .spaces, .ticks
]

private def member (c : Class) (t : Tok) : Bool :=
  match c with
  | .any => true
  | .asciiPunct => ![Tok.sp,.tab,.lf,.alpha,.digit,.other].contains t
  | .refChar => [Tok.alpha,.digit,.hash].contains t
  | .web => ![Tok.sp,.tab,.lf,.lt,.gt].contains t
  | .nonTick => t != Tok.tick
  | .hspace => t == Tok.sp || t == Tok.tab
  | .textStart => ![Tok.tick,.star,.under,.lb,.lf].contains t
  | .regular => ![Tok.bs,.tick,.amp,.lt,.star,.under,.bang,.lb,.rb,.lf,.sp].contains t
  | .stars => t == Tok.star
  | .underscores => t == Tok.under
  | .spaces => t == Tok.sp
  | .ticks => t == Tok.tick

inductive Sym where
  | span | atom (k : Kind) | one (c : Class) | many (c : Class)
  | seed | width | equal | body | more | shortStart | shorter | longer
  deriving Repr, DecidableEq, Hashable

inductive Flag where
  | bottom | unit
  deriving Repr, DecidableEq, Hashable

abbrev R := IG.Rule Sym Flag Tok
abbrev Cert := List R
abbrev Letter := Sym ⊕ Tok
private def N (s : Sym) : Letter := .inl s
private def T (t : Tok) : Letter := .inr t

private def next (k : Kind) : R := .copy .span [N (.atom k), N .span]
private def finish : R := .copy .span []
private def one (c : Class) (t : Tok) : R := .copy (.one c) [T t]
private def many (c : Class) : R := .copy (.many c) [N (.one c), N (.many c)]
private def stop (c : Class) : R := .copy (.many c) []

private def classRules (c : Class) : Cert :=
  many c :: stop c :: (alphabet.filter (member c)).map (one c)

private def quotedPunct : R := .copy (.atom .escape) [T .bs, N (.one .asciiPunct)]
private def quotedLF : R := .copy (.atom .escape) [T .bs,T .lf,N (.many .hspace)]
private def entity : R :=
  .copy (.atom .entity) [T .amp,N (.one .refChar),N (.many .refChar),T .semi]
private def auto : R := .copy (.atom .auto) [T .lt,N (.one .web),N (.many .web),T .gt]
private def raw : R := .copy (.atom .html) [T .lt,N (.many .any),T .gt]
private def stars : R := .copy (.atom .delim) [T .star,N (.many .stars)]
private def underscores : R := .copy (.atom .delim) [T .under,N (.many .underscores)]
private def image : R := .copy (.atom .image) [T .bang,T .lb]
private def link : R := .copy (.atom .link) [T .lb]
private def close : R := .copy (.atom .close) [T .rb]
private def direct : R := .copy (.atom .close) [T .rb,T .lp,N (.many .any),T .rp]
private def ref : R := .copy (.atom .close) [T .rb,T .lb,N (.many .any),T .rb]
private def br : R := .copy (.atom .br) [N (.many .spaces),T .lf,N (.many .hspace)]
private def prose : R := .copy (.atom .text) [N (.one .textStart),N (.many .regular)]
private def spaces : R := .copy (.atom .text) [T .sp,N (.many .spaces)]
private def literal : R := .copy (.atom .code) [T .tick,N (.many .ticks)]

private def plainRules : Cert := [
  quotedPunct, quotedLF, entity, auto, raw, stars, underscores, image, link,
  close, direct, ref, br, prose, spaces, literal
]

-- Index stack ⊥, f⊥, ..., fⁿ⊥. All three children get its full width.
private def beginCode : R := .push (.atom .code) .seed .bottom
private def positive : R := .push .seed .width .unit
private def grow : R := .push .width .width .unit
private def fork : R := .copy .width [N .equal,N .body,N .equal]
private def tick (s : Sym) : R := .pop s .unit [T .tick,N s]
private def exactEnd : R := .pop .equal .bottom []
private def nonTick (s : Sym) : R := .copy s [N (.one .nonTick),N .more]
private def endBody : R := .copy .more []
private def candidate (s : Sym) : R := .copy .more [N s,N .body]
private def shortFirst : R := .pop .shortStart .unit [T .tick,N .shorter]
private def shortEnd : R := .pop .shorter .unit []
private def longEnd : R := .pop .longer .bottom [T .tick,N (.many .ticks)]

private def codeRules : Cert := [
  beginCode, positive, grow, fork, tick .equal, exactEnd,
  nonTick .body, nonTick .more, endBody, candidate .shortStart, shortFirst, candidate .longer,
  tick .shorter, shortEnd, tick .longer, longEnd
]

/-- A finite table with no semantic predicates. Character classes expand
to ordinary terminal productions when the grammar is constructed. -/
def grammar : IG.Grammar Sym Flag Tok where
  start := .span
  rules := [finish] ++ priority.map next ++ plainRules ++ codeRules ++ classes.flatMap classRules

private def repeatCert (c : Class) (xs : List Tok) : Cert :=
  xs.foldr (fun t tail => many c :: one c t :: tail) [stop c]

private def equalCert (n : Nat) : Cert := List.replicate n (tick .equal) ++ [exactEnd]

private def internalCert (n m : Nat) : Cert :=
  if m < n then
    [candidate .shortStart, shortFirst] ++ List.replicate (m-1) (tick .shorter) ++ [shortEnd]
  else
    [candidate .longer] ++ List.replicate n (tick .longer) ++
      [longEnd] ++ repeatCert .ticks (List.replicate (m-n-1) .tick)

/-- One non-backtick must separate any two maximal runs. -/
private def bodyCert (width : Nat) : Nat → Sym → List Tok → Cert
  | _, _, [] => [endBody]
  | 0, _, _ => []
  | fuel+1, s, t :: ts =>
    if t = .tick then
      let (run, rest) := ts.span (· == Tok.tick)
      internalCert width (run.length+1) ++ bodyCert width fuel .body rest
    else nonTick s :: one .nonTick t :: bodyCert width fuel .more ts

private def codeCert (xs : List Tok) : Cert :=
  let (opening, tail) := xs.span (· == Tok.tick)
  let n := opening.length
  if tail.isEmpty then literal :: repeatCert .ticks opening.tail
  else
    let body := tail.take (tail.length - n)
    [beginCode, positive] ++ List.replicate (n-1) grow ++ [fork] ++
      equalCert n ++ bodyCert n body.length .body body ++ equalCert n

private def atomCert : Kind → List Tok → Cert
  | .escape, .bs :: .lf :: rest => quotedLF :: repeatCert .hspace rest
  | .escape, [.bs,t] => [quotedPunct, one .asciiPunct t]
  | .entity, .amp :: t :: rest => entity :: one .refChar t :: repeatCert .refChar rest.dropLast
  | .auto, .lt :: t :: rest => auto :: one .web t :: repeatCert .web rest.dropLast
  | .html, .lt :: rest => raw :: repeatCert .any rest.dropLast
  | .delim, .star :: rest => stars :: repeatCert .stars rest
  | .delim, .under :: rest => underscores :: repeatCert .underscores rest
  | .image, _ => [image]
  | .link, _ => [link]
  | .close, [.rb] => [close]
  | .close, .rb :: .lp :: tail => direct :: repeatCert .any tail.dropLast
  | .close, .rb :: .lb :: tail => ref :: repeatCert .any tail.dropLast
  | .br, xs =>
    let (left, right) := xs.span (· == Tok.sp)
    br :: repeatCert .spaces left ++ repeatCert .hspace right.tail
  | .text, .sp :: .sp :: tail => spaces :: repeatCert .spaces (.sp :: tail)
  | .text, t :: ts => prose :: one .textStart t :: repeatCert .regular ts
  | .code, ts => codeCert ts
  | _, _ => []

/-- Lexical and synthesized-attribute actions for atom alternatives. The
reserved punctuation retains its identity in the finite projection. -/
private def perform : Kind → State → Option State
  | .escape => escapeRule
  | .entity => entityRule
  | .code => codeRule
  | .auto => autoRule
  | .html => htmlRule
  | .delim => delimiterRule
  | .image => openBracket true
  | .link => openBracket false
  | .close => closeBracket
  | .br => breakRule
  | .text => textRule

private def guide : Nat → State → Option Cert
  | 0, s => if s.rest.isEmpty then some [finish] else none
  | fuel+1, s => do
    if s.rest.isEmpty then return [finish]
    let (k,t) ← priority.findSome? (fun k => (perform k s).map (k,·))
    let consumed := (s.rest.take (s.rest.length - t.rest.length)).map tokenize
    let tail ← guide fuel t
    return next k :: (atomCert k consumed ++ tail)

def certificate (refs : Refs) (src : String) : Option Cert :=
  guide src.length { refs, rest := src.toList }

/-- Separate a leftmost derivation at each Span → Atom Span production.
A terminal is contributed exactly once, by the rule that introduces it.
The ith measured length is the projected length of the ith Atom. -/
def actions (cert : Cert) : List (Kind × Nat) :=
  (cert.foldr (fun r (n, ks) => match r with
    | .copy .span [.inl (.atom k),.inl .span] => (0, (k,n) :: ks)
    | .copy _ rhs | .pop _ _ rhs => (n + (rhs.filter Sum.isRight).length, ks)
    | .push .. => (n, ks)) (0,[])).2

/-- A selected action may fire only if all earlier alternatives declined. -/
private def fireSelected (s : State) (chosen : Kind) : List Kind → Option State
  | [] => none
  | k :: ks =>
    if k = chosen then perform chosen s
    else if (perform k s).isNone then fireSelected s chosen ks else none

/-- Interpret the action and length of each atom on the original tape.
Lengths prevent unprojected spellings from changing the segmentation. -/
private def replay : List (Kind × Nat) → State → Option State
  | [], s => if s.rest.isEmpty then some s else none
  | (k,n) :: ks, s => do
    let t ← fireSelected s k priority
    guard (s.rest.length == n + t.rest.length)
    replay ks t

def table : IG.Table grammar := IG.Table.hashed grammar

def execute (refs : Refs) (src : String) (cert : Cert) : Option (List Inline × Nat) := do
  guard (table.check cert (src.toList.map tokenize))
  let t ← replay (actions cert) { refs, rest := src.toList }
  return (resolve t.items, cert.length)

def parse (refs : Refs) (src : String) : Option (List Inline × Nat) := do
  let cert ← certificate refs src
  execute refs src cert

private theorem ordered {s t : State} {chosen : Kind} {ks : List Kind}
    (h : fireSelected s chosen ks = some t) : ks.findSome? (fun k => perform k s) = some t := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    rw [fireSelected] at h
    rw [List.findSome?_cons]
    by_cases hk : k = chosen
    · subst k
      simp only [↓reduceIte] at h
      rw [h]
    · simp only [hk, ↓reduceIte] at h
      cases e : perform k s with
      | some _ => simp [e] at h
      | none => exact ih (by simpa [e] using h)

private theorem action_sound {s t : State} {k : Kind}
    (h : fireSelected s k priority = some t) : First productions s t := by
  apply first_iff.mpr
  exact ordered h

private theorem replay_sound {s t : State} {ks : List (Kind × Nat)}
    (h : replay ks s = some t) : InlineGrammar.Derives s t := by
  induction ks generalizing s with
  | nil =>
    rw [replay] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact .done (by simpa using ‹s.rest.isEmpty = true›)
    · contradiction
  | cons a ks ih =>
    obtain ⟨k,n⟩ := a
    rw [replay] at h
    obtain ⟨u, step, h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some.mp h
    exact .step (action_sound step) (ih h)

/-- Every successful replay certifies a genuine indexed derivation and a
semantically corresponding ordered inline judgment. No completeness of the
guide on arbitrary inputs is assumed in the proof. -/
theorem execute_sound {refs : Refs} {src : String} {cert : Cert}
    {xs : List Inline} {n : Nat} (h : execute refs src cert = some (xs,n)) :
    grammar.Generates (src.toList.map tokenize) ∧
    InlineGrammar.Generates refs src xs ∧ n = cert.length := by
  unfold execute at h
  obtain ⟨_, ok, h⟩ := Option.bind_eq_some.mp h
  obtain ⟨t, replayed, h⟩ := Option.bind_eq_some.mp h
  have ec := replay_sound replayed
  have chk : grammar.check cert (src.toList.map tokenize) = true := by
    simp [guard] at ok
    exact ok
  have eq : (resolve t.items, cert.length) = (xs,n) := Option.some.inj h
  exact ⟨grammar.check_sound chk, ⟨_, ec, (Prod.mk.inj eq).1⟩, (Prod.mk.inj eq).2.symm⟩

theorem parse_sound {refs : Refs} {src : String} {xs : List Inline} {n : Nat}
    (h : parse refs src = some (xs,n)) :
    grammar.Generates (src.toList.map tokenize) ∧ inlines refs src = xs := by
  obtain ⟨cert, _, checked⟩ := Option.bind_eq_some.mp h
  obtain ⟨ig, ok, _⟩ := execute_sound checked
  exact ⟨ig, inlines_iff.mpr ok⟩

private theorem choice {s : State} :
    (priority.findSome? (fun k => (perform k s).map (k,·))).map Prod.snd =
      derive productions s := by
  suffices ∀ ks : List Kind, (ks.findSome? (fun k => (perform k s).map (k,·))).map Prod.snd =
      ks.findSome? (fun k => perform k s) from this priority
  intro ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases e : perform k s <;> simp [e, ih]

private theorem planned (s : State) (fuel : Nat) (hf : s.rest.length ≤ fuel) :
    ∃ cert, guide fuel s = some cert := by
  induction fuel generalizing s with
  | zero =>
    simp at hf
    exact ⟨[finish], by simp [guide, hf]⟩
  | succ fuel ih =>
    by_cases empty : s.rest = []
    · exact ⟨[finish], by simp [guide, empty]⟩
    have progress := choice (s := s)
    cases h : priority.findSome? (fun k => (perform k s).map (k,·)) with
    | none =>
      rw [h] at progress
      exact False.elim (empty (stopped_iff.mp progress.symm))
    | some pair =>
      obtain ⟨k,t⟩ := pair
      rw [h] at progress
      have step : derive productions s = some t := progress.symm
      have := (step_progress step).2
      obtain ⟨tail,eq⟩ := ih t (by omega)
      simp [guide, empty, h, eq]

/-- The ordered planning pass always produces a candidate. Acceptance
additionally requires a valid indexed derivation and attributed replay. -/
theorem certificate_total (refs : Refs) (src : String) :
    ∃ cert, certificate refs src = some cert :=
  planned {refs, rest := src.toList} src.length (Nat.le_refl _)

end CM.SpanIG
