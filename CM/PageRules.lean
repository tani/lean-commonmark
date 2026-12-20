import CM.Ext.Runtime
import CM.Block

/-!
# Block syntax as a finite indexed grammar

All terminals are *character classes*, one per normalized scalar (one
implicit LF on an unterminated final line). No block type or indentation
measurement is stored in the terminal alphabet. Names below are constructors
for fixed productions, reused by the canonical derivation search.

A container pushes an index before its inner sequence. Each physical line
receives a copy of the path. Scope pops unfold inside-out, hence print the
markers in outer-to-inner order. A fence places a sentinel and n unary
indices above the path. Its candidate closing rows inherit independent
copies. A short row must leave at least one unary index. The closing row
must consume all of them before generating any surplus markers.
-/
namespace CM.PageIG

inductive Tok where
  | ws | tab | lf | gt | lt | star | plus | dash | low | dot | paren
  | digit | hash | eq | lb | back | wave | plain
  deriving DecidableEq, Repr, Hashable

def tok : Char → Tok
  | ' ' => .ws | '\t' => .tab | '\n' => .lf | '>' => .gt | '<' => .lt
  | '*' => .star | '+' => .plus | '-' => .dash | '_' => .low
  | '.' => .dot | ')' => .paren | '#' => .hash | '=' => .eq | '[' => .lb
  | '\x60' => .back | '~' => .wave
  | c => if c.isDigit then .digit else .plain

def alphabet : List Tok :=
  [.ws,.tab,.gt,.lt,.star,.plus,.dash,.low,.dot,.paren,.digit,.hash,.eq,.lb,.back,.wave,.plain]

/-- Includes the final physical line, even when its source ended at EOF. -/
def tape (src : BlockGrammar.Source) : List Tok :=
  src.toList.flatMap fun xs => xs.map tok ++ [.lf]

inductive K where
  | quote | item | blank | text | defn | setext (dash : Bool)
  | atx | thematic (ch : Tok) | indented | html | fence (ch : Tok)
  deriving DecidableEq, Repr, Inhabited, Hashable

def kinds : List K :=
  [.quote,.item,.blank,.text,.defn,.setext true,.setext false,.atx,
   .thematic .star,.thematic .low,.thematic .dash,.indented,.html,.fence .back,.fence .wave]

inductive Flag where
  | root | quote | item | base | mark
  deriving DecidableEq, Repr, Hashable

inductive N where
  | root | seq | block (k : K) | scope | marker | pad | text | tail
  | underline (c : Tok) | same (c : Tok)
  | seed (c : Tok) | grow (c : Tok) (i : Nat) | add (c : Tok) (i : Nat)
  | info (c : Tok) | rows (c : Tok) | short (c : Tok) | long (c : Tok)
  | other (c : Tok) | afterGap (c : Tok) | deep
  deriving DecidableEq, Repr, Hashable

abbrev R := IG.Rule N Flag Tok
abbrev Sym := N ⊕ Tok
abbrev Cert := List R
def v (x : N) : Sym := .inl x
def t (x : Tok) : Sym := .inr x

def start : R := .push .root .seq .root
def next (k : K) : R := .copy .seq [v (.block k), v .seq]
def done : R := .copy .seq []
def pad0 : R := .copy .pad []
def pad1 (c : Tok) : R := .copy .pad [t c, v .pad]
def char1 (c : Tok) : R := .copy .text [t c, v .text]
def text0 : R := .copy .text []
def moreLine : R := .copy .tail [v .scope, v .text, t .lf, v .tail]
def endLines : R := .copy .tail []
def bottom : R := .pop .scope .root []
def liftPath (f : Flag) : R := .pop .scope f [v .scope]
def quoteMark : R := .pop .scope .quote [v .scope, v .pad, t .gt]
def itemMark : R := .pop .scope .item [v .scope, v .pad, v .marker]
def bullet (c : Tok) : R := .copy .marker [t c]
def ordered (d : Tok) (n : Nat) : R :=
  .copy .marker (List.replicate n (t .digit) ++ [t d])

def same1 (c : Tok) : R := .copy (.same c) [t c,v (.same c)]
def same0 (c : Tok) : R := .copy (.same c) []
def underline (c : Tok) : R := .copy (.underline c) [t c,v (.same c),v .pad,t .lf]

def blockRule (k : K) : R :=
  let lead := [v .scope, v .pad]
  let rows := [v .text,t .lf,v .tail]
  match k with
  | .quote => .push (.block k) .seq .quote
  | .item => .push (.block k) .seq .item
  | .blank => .copy (.block k) (lead ++ [t .lf])
  | .text | .indented => .copy (.block k) (lead ++ rows)
  | .defn => .copy (.block k) (lead ++ [t .lb] ++ rows)
  | .html => .copy (.block k) (lead ++ [t .lt] ++ rows)
  | .setext dash => .copy (.block k) (lead ++ rows ++
        [v .scope,v .pad,v (.underline (if dash then .dash else .eq))])
  | .atx => .copy (.block k) (lead ++ [t .hash, v .text, t .lf])
  | .thematic c => .copy (.block k) (lead ++
        [t c, v .pad, t c, v .pad, t c, v (.afterGap c), t .lf])
  | .fence c => .copy (.block k) (lead ++ [v (.seed c)])

def themeStep (c u : Tok) : R := .copy (.afterGap c) [t u,v (.afterGap c)]
def themeEnd (c : Tok) : R := .copy (.afterGap c) []

def seed (c : Tok) : R := .push (.seed c) (.grow c 0) .base
def grow (c : Tok) (j : Nat) : R := .copy (.grow c j) [t c,v (.add c j)]
def add (c : Tok) (j : Nat) : R := .push (.add c j) (.grow c (min 3 (j+1))) .mark
def openEnd (c : Tok) : R := .copy (.grow c 3) [v (.info c),t .lf,v (.rows c)]
def info0 (c : Tok) : R := .copy (.info c) []
def info1 (c d : Tok) : R := .copy (.info c) [t d,v (if c == .back then .info c else .text)]
def unclosed (c : Tok) : R := .copy (.rows c) []
def candidate (c : Tok) (close : Bool) : R := .copy (.rows c)
  ([v .scope,v .pad,v (if close then .long c else .short c),v .pad,t .lf] ++
    (if close then [] else [v (.rows c)]))
def short1 (c : Tok) : R := .pop (.short c) .mark [t c,v (.short c)]
def short0 (c : Tok) : R := .pop (.short c) .mark []
def long1 (c : Tok) : R := .pop (.long c) .mark [t c,v (.long c)]
def long0 (c : Tok) : R := .pop (.long c) .base [v (.same c)]
def content (c : Tok) : R :=
  .copy (.rows c) [v .scope,v .pad,v (.other c),t .lf,v (.rows c)]
def otherNext (c : Tok) : R := .copy (.other c) [t c,v (.other c)]
def otherEnd (c u : Tok) : R := .copy (.other c) [t u,v .text]
def gapStart (c u : Tok) : R := .copy (.other c) [t u,v .pad,v (.afterGap c)]
def gapEnd (c u : Tok) : R := .copy (.afterGap c) [t u,v .text]
def deepLine (c : Tok) : R := .copy (.rows c) [v .scope,v .pad,v .deep,v .text,t .lf,v (.rows c)]
def deep4 : R := .copy .deep (List.replicate 4 (t .ws))
def deepTab : R := .copy .deep [t .tab]

def visible : List Tok := alphabet.filter (fun x => x != .ws && x != .tab)

def fenceRules (c : Tok) : Cert :=
  [seed c,openEnd c,info0 c,unclosed c,candidate c false,candidate c true,
   short1 c,short0 c,long1 c,long0 c,content c,otherNext c,deepLine c,
   gapStart c .ws,gapStart c .tab] ++
  (List.range 4).flatMap (fun j => [grow c j,add c j]) ++
  (alphabet.filter (· != c)).map (info1 c) ++
  (visible.filter (· != c)).map (otherEnd c) ++ visible.map (gapEnd c)

/-- Fixed production list, independent of the input and of the tests. -/
def grammar : IG.Grammar N Flag Tok where
  start := .root
  rules :=
    [start,done,pad0,pad1 .ws,pad1 .tab,text0,moreLine,endLines,bottom,
     liftPath .quote,liftPath .item,liftPath .base,liftPath .mark,
     quoteMark,itemMark,deep4,deepTab,bullet .star,bullet .dash,bullet .plus,
     underline .dash,underline .eq] ++
    alphabet.map char1 ++ kinds.map next ++ kinds.map blockRule ++
    [Tok.dot,.paren].flatMap (fun c => (List.range 9).map (fun i => ordered c (i+1))) ++
    [Tok.dash,.eq,.back,.wave].flatMap (fun c => [same1 c,same0 c]) ++
    [Tok.star,.dash,.low].flatMap (fun c => [themeEnd c,themeStep c c,themeStep c .ws,themeStep c .tab]) ++
    fenceRules .back ++ fenceRules .wave

end CM.PageIG
