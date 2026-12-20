import CM.Surface
import CM.Whole.Analysis

/-!
# An attributed string-to-forest transduction

Finite inference schemata with unbounded data. Block dispatch, scanner
steps and delimiter resolution use the existing priority and attribute
operations. No output encoding or packet budget is involved.
-/
namespace CM.Transducer
open Whole BlockGrammar
open Whole.References

/-- Inherited depth and sibling budgets follow the executable grammar.
A nested computation returns its end position and ordered definitions
to the continuation in the parent. -/
inductive Walk (src : Source) : Input → Nat → Nat → Progress → Progress → Prop where
  | depth : Walk src i 0 n c c
  | endSeq : Walk src i (d+1) 0 c c
  | stop : dispatch src i c = .stop → Walk src i (d+1) (n+1) c c
  | next : dispatch src i c = .advance t → Walk src i (d+1) n t u →
      Walk src i (d+1) (n+1) c u
  | nest {merge : Sequence → Sequence} :
      dispatch src i c = .enter j merge →
      Walk src j d (src.size - j.idx) ⟨{},j.idx,c.events⟩ x →
      Walk src i (d+1) n ⟨merge x.seq,x.pos,x.events⟩ u →
      Walk src i (d+1) (n+1) c u

theorem walk_sound {src i d n c u} (h : Walk src i d n c u) :
    walk src i d n c = u := by
  induction h with
  | depth => rfl
  | endSeq => rfl
  | stop e => rw [walk,siblings,e]
  | next e _ ih => rw [walk,siblings,e]; exact ih
  | nest e _ _ inner rest =>
    rw [walk,siblings,e]
    simp only [inner]
    exact rest

theorem walk_complete (src : Source) (i : Input) (d n : Nat) (c : Progress) :
    Walk src i d n c (walk src i d n c) := by
  induction d generalizing i n c with
  | zero => exact .depth
  | succ d sub =>
    induction n generalizing c with
    | zero => exact .endSeq
    | succ n ih =>
      rw [walk,siblings]
      cases e : dispatch src i c with
      | stop => exact .stop e
      | advance t => exact .next e (ih t)
      | enter j merge => exact .nest e (sub j _ _) (ih _)

def BlocksOut (s : String) (bs : List Block) (ds : References.Tape) : Prop :=
  let src := splitSource s
  ∃ u, Walk src ⟨#[],0,none⟩ (s.length+1) src.size ⟨{},0,[]⟩ u ∧
    u.seq.finish.reverse = bs ∧ u.events = ds

theorem blocks_out (s : String) (bs : List Block) (ds : References.Tape) :
    BlocksOut s bs ds ↔ extract s = (bs,ds) := by
  unfold BlocksOut extract
  dsimp only
  constructor
  · rintro ⟨u,h,rfl,rfl⟩
    rw [walk_sound h]
  · intro e
    exact ⟨_,walk_complete _ _ _ _ _,Prod.mk.inj e⟩

open Whole.Deferred
inductive Scan (m : Presence) : Nat → Plan → Plan → Prop where
  | done : Scan m 0 s s
  | stop : Deferred.step m s = none → Scan m (n+1) s s
  | next : Deferred.step m s = some t → Scan m n t u → Scan m (n+1) s u

theorem scan_iff (m : Presence) (n : Nat) (s u : Plan) :
    Scan m n s u ↔ (Deferred.run m n s).1 = u := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h; cases h; rfl
    · change s = u → _
      rintro rfl; exact .done
  | succ n ih =>
    rw [Deferred.run]
    cases e : Deferred.step m s with
    | none =>
      change _ ↔ s = u
      constructor
      · intro h; cases h <;> simp_all
      · rintro rfl; exact .stop e
    | some t =>
      change _ ↔ (Deferred.run m n t).1 = u
      rw [← ih]
      constructor
      · intro h; cases h <;> simp_all
      · exact .next e

open Surface.Pending
/-- The scanner emits commands in reverse order. A wrap consumes
exactly the delimited suffix and preserves the unresolved destination. -/
inductive Emit : List Deferred.Action → Stack → Prop where
  | nil : Emit [] []
  | push : Emit cs st → Emit (.push xs :: cs) (xs.map liftItem ++ st)
  | wrap : Emit cs st → Emit (.wrap img gift k :: cs)
      (.node ((if img then Surface.Inline.image else Surface.Inline.link)
         (Surface.destination gift) (resolve (st.take (k-1)))) :: st.drop k)

theorem emit_iff (cs : List Deferred.Action) (st : Stack) :
    Emit cs st ↔ Surface.Pending.execute cs = st := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | push _ ih => rw [Surface.Pending.execute,ih]
    | @wrap _ _ img _ _ _ ih =>
      rw [Surface.Pending.execute,ih]; cases img <;> rfl
  · rintro rfl
    induction cs with
    | nil => exact .nil
    | cons a cs ih =>
      cases a with
      | push => exact .push ih
      | wrap img gift k => cases img <;> exact .wrap ih

def Leaves (m : Presence) (s : String) (xs : List Surface.Inline) : Prop :=
  ∃ u st, Scan m s.length {rest := s.toList} u ∧ Emit u.commands st ∧ resolve st = xs

theorem leaves_iff (m : Presence) (s : String) (xs : List Surface.Inline) :
    Leaves m s xs ↔ Surface.inlines m s = xs := by
  simp only [Leaves,scan_iff,emit_iff,Surface.inlines,Deferred.plan]
  constructor
  · rintro ⟨_,_,rfl,rfl,e⟩; exact e
  · exact fun e => ⟨_,_,rfl,rfl,e⟩


inductive Build (env : Presence) : Block → Surface.Tree → Prop where
  | paragraph {src xs} : Leaves env src xs → Build env (.para src) (.para xs)
  | heading {n src xs} : Leaves env src xs → Build env (.heading n src) (.heading n xs)
  | thematic : Build env .thematic .thematic
  | code {i s} : Build env (.code i s) (.code i s)
  | raw {s} : Build env (.raw s) (.raw s)
  | quote {bs ts} : Each (Build env) bs ts → Build env (.quote bs) (.quote ts)
  | list {n tight bs ts} : Each (Each (Build env)) bs ts →
      Build env (.list n tight bs) (.list n tight ts)

theorem build_iff (env : Presence) (b : Block) (t : Surface.Tree) :
    Build env b t ↔ Surface.tree env b = t := by
  induction b using Surface.tree.induct generalizing t with
  | case1 s =>
    rw [Surface.tree]
    constructor
    · intro h; cases h with | paragraph e => rw [(leaves_iff ..).mp e]
    · rintro rfl; exact .paragraph ((leaves_iff ..).mpr rfl)
  | case2 n s =>
    rw [Surface.tree]
    constructor
    · intro h; cases h with | heading e => rw [(leaves_iff ..).mp e]
    · rintro rfl; exact .heading ((leaves_iff ..).mpr rfl)
  | case3 =>
    rw [Surface.tree]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .thematic
  | case4 i s =>
    rw [Surface.tree]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .code
  | case5 s =>
    rw [Surface.tree]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .raw
  | case6 bs ih =>
    rw [Surface.tree]
    constructor
    · intro h; cases h with | quote e => rw [(each_iff ih _).mp e]
    · rintro rfl; exact .quote ((each_iff ih _).mpr rfl)
  | case7 n tight bs ih =>
    rw [Surface.tree]
    have inner := fun xs h => each_iff (ih xs h)
    constructor
    · intro h; cases h with | list e => rw [(each_iff inner _).mp e]
    · rintro rfl; exact .list ((each_iff inner _).mpr rfl)

/-- The document rule shares the ordered binding tape across all leaves.
Only key presence is passed into the syntax rules. -/
inductive Translate : Chars → Surface.Document → Prop where
  | document : BlocksOut (normalize (String.mk xs)) bs ds →
      Each (Build (Surface.presence ds)) bs ts → Translate xs ⟨ds,ts⟩

theorem translate_iff (xs : Chars) (d : Surface.Document) :
    Translate xs d ↔ Surface.parse (String.mk xs) = d := by
  constructor
  · intro h
    cases h with
    | @document bs ds ts h b =>
      rw [Surface.parse,(blocks_out ..).mp h]
      exact congrArg (Surface.Document.mk ds)
        ((each_iff (f := Surface.tree (Surface.presence ds))
          (fun x _ t => build_iff _ x t) ts).mp b)
  · rintro rfl
    rw [Surface.parse]
    cases e : extract (normalize (String.mk xs)) with
    | mk bs ds =>
      apply Translate.document ((blocks_out ..).mpr e)
      exact (each_iff (f := Surface.tree (Surface.presence ds))
        (fun x _ t => build_iff _ x t) _).mpr rfl

theorem total (xs : Chars) : ∃ d, Translate xs d :=
  ⟨_,(translate_iff _ _).mpr rfl⟩

theorem functional {xs d e} (h : Translate xs d) (k : Translate xs e) : d = e :=
  ((translate_iff _ _).mp h).symm.trans ((translate_iff _ _).mp k)

theorem semantics {xs d} (h : Translate xs d) :
    Surface.interpret d = CM.parse (String.mk xs) ∧
    Html.render (Surface.interpret d) = CM.toHtml (String.mk xs) := by
  rw [← (translate_iff _ _).mp h]
  exact ⟨Surface.interpret_parse _,Surface.html_eq _⟩

end CM.Transducer
