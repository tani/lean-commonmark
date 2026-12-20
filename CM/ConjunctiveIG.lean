import CM.PageIG
import CM.SpanProof
import CM.ConjunctiveTracks
import CM.Ext.Language
import CM.PageRules
import CM.SpanIG

/-! A literal embedding of the original Aho rules. Only the start name
and the finite list of heads need to be represented in the target. -/
namespace CM.CIG

variable {N F T : Type}

/-- Induction principle for proving invariants of recursive rules. -/
def Holds (I : N → List F → List T → Prop) : Expr N F T → List F → List T → Prop
  | .fail, _, _ => False
  | .eps, _, w => w = []
  | .call x, s, w => I x s w
  | .read a p, s, w => ∃ v, w = a::v ∧ Holds I p s v
  | .cat p q, s, w => ∃ u v, w = u ++ v ∧ Holds I p s u ∧ Holds I q s v
  | .both p q, s, w => Holds I p s w ∧ Holds I q s w
  | .alt p q, s, w => Holds I p s w ∨ Holds I q s w
  | .push k p, s, w => Holds I p (k::s) w
  | .pop k p, s, w => ∃ t, s = k::t ∧ Holds I p t w

theorem invariant (g : Grammar N F T) (I : N → List F → List T → Prop)
    (step : ∀ x s w, Holds I (g.rhs x) s w → I x s w)
    {p s w} (h : Derives g p s w) : Holds I p s w := by
  induction h with
  | eps => exact rfl
  | call _ ih => exact step _ _ _ ih
  | read _ ih => exact ⟨_,rfl,ih⟩
  | cat _ _ l r => exact ⟨_,_,rfl,l,r⟩
  | left _ ih => exact Or.inl ih
  | right _ ih => exact Or.inr ih
  | both _ _ l r => exact ⟨l,r⟩
  | push _ ih => exact ih
  | pop _ ih => exact ⟨_,rfl,ih⟩

namespace Embed
variable (g : IG.Grammar N F T) [DecidableEq N]

def head : IG.Rule N F T → N
  | .copy x _ | .push x .. | .pop x .. => x

def names := g.start :: g.rules.map head
abbrev Key := {x // x ∈ names g}
abbrev R := Expr (Key g) F T
def ref (x : N) : R g := if h : x ∈ names g then .call ⟨x,h⟩ else .fail

def form : IG.Form N T → R g
  | [] => .eps
  | .inr a::xs => .read a (form xs)
  | .inl x::xs => .cat (ref g x) (form xs)

def rule : IG.Rule N F T → R g
  | .copy _ rhs => form g rhs
  | .push _ y k => .push k (ref g y)
  | .pop _ k rhs => .pop k (form g rhs)

def choices (x : N) (rs : List (IG.Rule N F T)) : R g :=
  rs.foldr (fun r p => if head r = x then .alt (rule g r) p else p) .fail

def compile : Grammar (Key g) F T where
  names := (names g).attach
  complete := List.mem_attach _
  start := ⟨g.start,List.mem_cons_self⟩
  rhs x := choices g x.val g.rules

private theorem choose {x r s w} (m : r ∈ g.rules) (e : head r = x)
    (d : Derives (compile g) (rule g r) s w) :
    Derives (compile g) (ref g x) s w := by
  subst x
  have key : head r ∈ names g := List.mem_cons_of_mem _ (List.mem_map_of_mem m)
  rw [ref,dif_pos key,unfold_call]
  change Derives _ (choices g (head r) g.rules) _ _
  suffices ∀ rs, r ∈ rs → Derives (compile g) (choices g (head r) rs) s w from this _ m
  intro rs mem
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [choices,List.foldr_cons]
    rcases List.mem_cons.mp mem with eq|h
    · subst a; rw [if_pos rfl]; exact .left d
    · split
      · exact .right (ih h)
      · exact ih h

theorem complete {x s w} (h : g.Derives x s w) : Derives (compile g) (ref g x) s w := by
  refine IG.Grammar.Derives.rec
    (motive_1 := fun x s w _ => Derives (compile g) (ref g x) s w)
    (motive_2 := fun s rhs w _ => Derives (compile g) (form g rhs) s w)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s w m _ ih; exact choose g m rfl ih
  · intro x y k s w m _ ih; exact choose g m rfl (.push ih)
  · intro x k rhs s w m _ ih; exact choose g m rfl (.pop ih)
  · intro s; exact .eps
  · intro a rhs s w h ih; exact .read ih
  · intro x rhs s u v a b l r; exact .cat l r

private def meaning (x : Key g) := g.Derives x.val

private theorem ref_sound {x s w} (d : Holds (meaning g) (ref g x) s w) : g.Derives x s w := by
  unfold ref at d
  split at d
  · exact d
  · exact False.elim d

private theorem form_sound {s w rhs} (h : Holds (meaning g) (form g rhs) s w) :
    g.Expands s rhs w := by
  induction rhs generalizing w with
  | nil => change w = [] at h; subst w; exact .nil
  | cons a rhs ih =>
    cases a with
    | inr t =>
      rw [form,Holds] at h
      obtain ⟨v,rfl,d⟩ := h
      exact .terminal (ih d)
    | inl x =>
      rw [form,Holds] at h
      obtain ⟨u,v,rfl,d,e⟩ := h
      exact .child (ref_sound g d) (ih e)

private theorem step (x : Key g) (s w) (h : Holds (meaning g) ((compile g).rhs x) s w) :
    meaning g x s w := by
  have hit (rs : List (IG.Rule N F T)) (a : Holds (meaning g) (choices g x.val rs) s w) :
      ∃ r ∈ rs, head r = x.val ∧ Holds (meaning g) (rule g r) s w := by
    induction rs with
    | nil => exact False.elim a
    | cons r rs ih =>
      rw [choices,List.foldr_cons] at a
      split at a
      · rename_i eq
        rw [Holds] at a
        rcases a with d | d
        · exact ⟨_,List.mem_cons_self,eq,d⟩
        · obtain ⟨u,m,e,b⟩ := ih d; exact ⟨_,List.mem_cons_of_mem _ m,e,b⟩
      · obtain ⟨u,m,e,b⟩ := ih a; exact ⟨_,List.mem_cons_of_mem _ m,e,b⟩
  obtain ⟨r,m,e,d⟩ := hit g.rules h
  unfold meaning
  rw [← e]
  cases r with
  | copy => exact .copy m (form_sound g d)
  | push => exact .push m (ref_sound g d)
  | pop =>
    rw [rule,Holds] at d
    obtain ⟨t,rfl,b⟩ := d
    exact .pop m (form_sound g b)

theorem iff_generate (w : List T) : (compile g).Generates w ↔ g.Generates w := by
  constructor
  · intro h
    exact invariant (compile g) (meaning g) (step g) h
  · intro h
    have d := complete g h
    rw [ref,dif_pos (show g.start ∈ names g from List.mem_cons_self)] at d
    exact d

end Embed

theorem of_indexed {L : IG.Lang T} (h : IG.Indexed L) : Conjunctive L := by
  classical
  obtain ⟨A,B,g,e⟩ := h
  exact ⟨_,_,Embed.compile g, fun w => (Embed.iff_generate g w).trans (e w)⟩

def blocks := Embed.compile PageIG.grammar
def inlines := Embed.compile SpanIG.grammar

theorem blocks_iff (w) : blocks.Generates w ↔ PageIG.grammar.Generates w :=
  Embed.iff_generate _ w

theorem inlines_iff (w) : inlines.Generates w ↔ SpanIG.grammar.Generates w :=
  Embed.iff_generate _ w

theorem page_sound {s : String} {d : Document} (h : PageIG.parse s = some d) :
    blocks.Generates (PageIG.tape (PageIG.source s)) :=
  (blocks_iff _).mpr (PageIG.parse_sound h)

theorem span_universal (w : List SpanIG.Tok) : inlines.Generates w :=
  (inlines_iff w).mpr (SpanIG.universal w)

end CM.CIG
