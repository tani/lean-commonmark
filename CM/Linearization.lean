import CM.MCFG

/-!
# Translating conventional linear MCFG rules to tuple expressions

Every daughter binds a block of distinct variable names to its components.
The parent gives a list of concatenations of variables and terminal strings.
Its flattened list of variable mentions must be a subpermutation of the
daughter variables. Components may be deleted. Empty outputs are allowed.

The rule translation is independent of the ambient grammar. It works for
arbitrary daughter arities and computes the specified output arity.
-/
namespace CM.Linearization
open MCFG

variable {T X D : Type}

/-- One-step expansion of a tuple expression. Child calls are interpreted
by a set of permitted tuples. The same compiler works for every such
interpretation, including the least relations of recursive grammars. -/
structure Interface (T : Type) where
  accept : Nat → Tuple T → Prop

namespace Interface

inductive Yields (g : Interface T) : TupleExpr T → Tuple T → Prop where
  | eps : Yields g .eps [[]]
  | lit {t} : Yields g (.lit t) [[t]]
  | call {x k ws} : ws.length = k → g.accept x ws → Yields g (.call x k) ws
  | prod {l r u v} : Yields g l u → Yields g r v → Yields g (.prod l r) (u ++ v)
  | swap {e x y zs} : Yields g e (x :: y :: zs) → Yields g (.swap e) (y :: x :: zs)
  | rot {e x zs} : Yields g e (x :: zs) → Yields g (.rot e) (zs ++ [x])
  | merge {e x y zs} : Yields g e (x :: y :: zs) → Yields g (.merge e) ((x ++ y) :: zs)
  | drop {e x zs} : Yields g e (x :: zs) → Yields g (.drop e) zs

theorem Yields.length {g : Interface T} {e : TupleExpr T} {ws : Tuple T}
    (d : g.Yields e ws) : ws.length = e.arity := by
  induction d <;> simp_all [TupleExpr.arity] <;> omega

def ofMCFG (g : MCFG T) : Interface T :=
  ⟨fun x ws => g.Yields (.call x ws.length) ws⟩

theorem of_iff {g : MCFG T} {e : TupleExpr T} {ws : Tuple T} :
    (ofMCFG g).Yields e ws ↔ g.Yields e ws := by
  constructor
  · intro d
    induction d with
    | eps => exact .eps
    | lit => exact .lit
    | call eq h => subst eq; exact h
    | prod _ _ l r => exact .prod l r
    | swap _ ih => exact .swap ih
    | rot _ ih => exact .rot ih
    | merge _ ih => exact .merge ih
    | drop _ ih => exact .drop ih
  · intro d
    induction d with
    | eps => exact .eps
    | lit => exact .lit
    | @call x rhs ws h t _ =>
      refine .call t.length ?_
      change g.Yields (.call x ws.length) ws
      rw [t.length]
      exact .call h t
    | prod _ _ l r => exact .prod l r
    | swap _ ih => exact .swap ih
    | rot _ ih => exact .rot ih
    | merge _ ih => exact .merge ih
    | drop _ ih => exact .drop ih

end Interface

private def Encodes (g : Interface T) (e : TupleExpr T)
    (env : D → X → List T) (ok : D → Prop) (rows : List (List X)) : Prop :=
  e.arity = rows.length ∧
  ∀ ws, g.Yields e ws ↔ ∃ d, ok d ∧ ws = rows.map (fun r => r.flatMap (env d))

private def Route (p q : List (List X)) : Prop :=
  ∀ (T : Type) (e : TupleExpr T), ∃ f, ∀ {D : Type} (g : Interface T)
    (env : D → X → List T) (ok : D → Prop),
    Encodes g e env ok p → Encodes g f env ok q

private theorem stay (p : List (List X)) : Route p p :=
  fun _ e => ⟨e, fun _ _ _ h => h⟩

private theorem Route.thenDo {p q r : List (List X)} (a : Route p q)
    (b : Route q r) : Route p r := by
  intro T e
  obtain ⟨f,hf⟩ := a T e
  obtain ⟨k,hk⟩ := b T f
  exact ⟨k, fun g v h hp => hk g v h (hf g v h hp)⟩

private theorem shift (x : List X) (xs : List (List X)) :
    Route (x :: xs) (xs ++ [x]) := by
  intro T e
  refine ⟨e.rot, ?_⟩
  intro D g env ok h
  refine ⟨by simp [TupleExpr.arity, h.1], ?_⟩
  intro ws
  constructor
  · intro t
    cases t with
    | rot hy =>
      obtain ⟨d,hd,eq⟩ := (h.2 _).mp hy
      simp only [List.map_cons, List.cons.injEq] at eq
      exact ⟨d,hd,by simp [eq.1,eq.2]⟩
  · rintro ⟨d,hd,rfl⟩
    rw [List.map_append, List.map_singleton]
    exact .rot ((h.2 _).mpr ⟨d,hd,rfl⟩)

private theorem swap (x y : List X) (xs : List (List X)) :
    Route (x :: y :: xs) (y :: x :: xs) := by
  intro T e
  refine ⟨e.swap, ?_⟩
  intro D g env ok h
  refine ⟨by simp [TupleExpr.arity, h.1], ?_⟩
  intro ws
  constructor
  · intro t
    cases t with
    | swap hy =>
      obtain ⟨d,hd,eq⟩ := (h.2 _).mp hy
      simp only [List.map_cons, List.cons.injEq] at eq
      exact ⟨d,hd,by simp [eq.1,eq.2.1,eq.2.2]⟩
  · rintro ⟨d,hd,rfl⟩
    exact .swap ((h.2 _).mpr ⟨d,hd,rfl⟩)

private theorem erase (x : List X) (xs : List (List X)) :
    Route (x :: xs) xs := by
  intro T e
  refine ⟨e.drop, ?_⟩
  intro D g env ok h
  refine ⟨by simp [TupleExpr.arity, h.1], ?_⟩
  intro ws
  constructor
  · intro t
    cases t with
    | drop hy =>
      obtain ⟨d,hd,eq⟩ := (h.2 _).mp hy
      exact ⟨d,hd,(List.cons.inj eq).2⟩
  · rintro ⟨d,hd,rfl⟩
    exact .drop (x := x.flatMap (env d)) ((h.2 _).mpr ⟨d,hd,rfl⟩)

private theorem combine (x y : List X) (xs : List (List X)) :
    Route (x :: y :: xs) ((x ++ y) :: xs) := by
  intro T e
  refine ⟨e.merge, ?_⟩
  intro D g env ok h
  refine ⟨by simp [TupleExpr.arity, h.1], ?_⟩
  intro ws
  constructor
  · intro t
    cases t with
    | merge hy =>
      obtain ⟨d,hd,eq⟩ := (h.2 _).mp hy
      simp only [List.map_cons, List.cons.injEq] at eq
      exact ⟨d,hd,by simp [eq.1,eq.2.1,eq.2.2]⟩
  · rintro ⟨d,hd,rfl⟩
    rw [List.map_cons,List.flatMap_append]
    exact .merge ((h.2 _).mpr ⟨d,hd,rfl⟩)

private theorem rotate (xs ys : List (List X)) :
    Route (xs ++ ys) (ys ++ xs) := by
  induction xs generalizing ys with
  | nil => simpa using stay ys
  | cons x xs ih =>
    have w : Route _ ((ys ++ [x]) ++ xs) := (shift x (xs ++ ys)).thenDo (by
      rw [List.append_assoc]
      exact ih (ys ++ [x]))
    simpa [List.append_assoc] using w

private theorem permute {xs ys : List (List X)} (p : xs.Perm ys) (pre : List (List X)) :
    Route (pre ++ xs) (pre ++ ys) := by
  induction p generalizing pre with
  | nil => exact stay _
  | cons x _ ih => simpa using ih (pre ++ [x])
  | swap x y xs =>
    exact (rotate pre _).thenDo ((swap y x (xs ++ pre)).thenDo (rotate (x::y::xs) pre))
  | trans _ _ ih₁ ih₂ => exact (ih₁ pre).thenDo (ih₂ pre)

private theorem eraseMany (xs ys : List (List X)) : Route (xs ++ ys) ys := by
  induction xs with
  | nil => exact stay _
  | cons x xs ih => exact (erase x _).thenDo ih

private def splitAtoms (xs : List X) : List (List X) := xs.map fun x => [x]

private theorem concat (acc xs : List X) (after : List (List X)) :
    Route (acc :: (splitAtoms xs ++ after)) ((acc ++ xs) :: after) := by
  induction xs generalizing acc with
  | nil => simpa [splitAtoms] using stay (acc :: after)
  | cons x xs ih =>
    simpa [splitAtoms] using (combine acc [x] (splitAtoms xs ++ after)).thenDo
      (ih (acc ++ [x]))

private theorem assemble (rows after : List (List X)) (ne : ∀ r ∈ rows, r ≠ []) :
    Route (splitAtoms rows.flatten ++ after) (after ++ rows) := by
  induction rows generalizing after with
  | nil => simpa [splitAtoms] using stay after
  | cons r rows ih =>
    have hn := ne r (by simp)
    cases r with
    | nil => contradiction
    | cons x xs =>
      have h₁ := concat [x] xs (splitAtoms rows.flatten ++ after)
      have h₂ := shift (x::xs) (splitAtoms rows.flatten ++ after)
      have h₃ := ih (after ++ [x::xs]) (fun y hy => ne y (by simp [hy]))
      rw [← List.append_assoc] at h₃
      simpa [splitAtoms] using (h₁.thenDo h₂).thenDo h₃

private theorem route (xs : List X) (rows : List (List X))
    (lin : ∃ unused, xs.Perm (unused ++ rows.flatten))
    (ne : ∀ r ∈ rows, r ≠ []) : Route (splitAtoms xs) rows := by
  obtain ⟨extra,h⟩ := lin
  have p : (splitAtoms xs).Perm (splitAtoms extra ++ splitAtoms rows.flatten) := by
    simpa [splitAtoms] using h.map (fun x => [x])
  have rel : Route (splitAtoms xs) (splitAtoms extra ++ splitAtoms rows.flatten) := by
    simpa using permute p []
  exact rel.thenDo ((eraseMany _ _).thenDo (by simpa using assemble rows [] ne))


/-- Distinct names for the components provided by this call. Multiple
calls to the same nonterminal are separate daughters. -/
structure Daughter where
  name : Nat
  slots : List Nat

abbrev Atom (T : Type) := Nat ⊕ List T
abbrev Rows (T : Type) := List (List (Atom T))
abbrev Val (T : Type) := Nat → List T

def eval (v : Val T) : Atom T → List T
  | .inl i => v i
  | .inr word => word

def Fits (g : Interface T) (ds : List Daughter) (v : Val T) : Prop :=
  ∀ d ∈ ds, g.Yields (.call d.name d.slots.length) (d.slots.map v)

def inputs (ds : List Daughter) : List Nat := ds.flatMap Daughter.slots

def mentions (r : List (Atom T)) := r.filterMap Sum.getLeft?

/-- An ordinary linear rule. A variable can occur at most once, across the
entire tuple of concatenations. An unused variable in a daughter still
requires the associated call to have a derivation. -/
def Linear (ds : List Daughter) (out : Rows T) : Prop :=
  (inputs ds).Nodup ∧ ∃ unused, (inputs ds).Perm (unused ++ mentions out.flatten)

private def calls : List Daughter → TupleExpr T
  | [] => .drop .eps
  | d :: ds => .prod (.call d.name d.slots.length) (calls ds)

private theorem calls_arity (ds : List Daughter) :
    (calls (T := T) ds).arity = (inputs ds).length := by
  induction ds <;> simp_all [calls, inputs, TupleExpr.arity]

private theorem assign {xs : List Nat} {ws : Tuple T}
    (nd : xs.Nodup) (eq : ws.length = xs.length) :
    ∃ v : Val T, ws = xs.map v := by
  induction xs generalizing ws with
  | nil =>
    rw [List.length_nil,List.length_eq_zero_iff] at eq
    exact ⟨fun _ => [],eq⟩
  | cons x xs ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    cases ws with
    | nil => simp at eq
    | cons w ws =>
      obtain ⟨v,rfl⟩ := ih nd' (by simpa using eq)
      refine ⟨fun i => if i = x then w else v i, ?_⟩
      rw [List.map_cons, if_pos rfl]
      congr 1
      exact List.map_congr_left (by
        intro i hi
        have ne : i ≠ x := fun he => no (he ▸ hi)
        simp [ne])

private theorem calls_iff (ds : List Daughter) (nd : (inputs ds).Nodup)
    (g : Interface T) (ws : Tuple T) :
    g.Yields (calls ds) ws ↔ ∃ v, Fits g ds v ∧ ws = (inputs ds).map v := by
  induction ds generalizing ws with
  | nil =>
    constructor
    · intro d
      cases d with
      | drop e =>
        cases e
        exact ⟨fun _ => [], by simp [Fits], rfl⟩
    · rintro ⟨v,_,rfl⟩
      exact .drop .eps
  | cons d ds ih =>
    rw [calls]
    change (d.slots ++ inputs ds).Nodup at nd
    obtain ⟨nd₁, nd₂, disj⟩ := List.pairwise_append.mp nd
    have ins : inputs (d :: ds) = d.slots ++ inputs ds := rfl
    rw [ins]
    constructor
    · intro tree
      cases tree with
      | prod hd hr =>
        obtain ⟨v,rfl⟩ := assign nd₁ hd.length
        obtain ⟨w,ok,rfl⟩ := (ih nd₂ _).mp hr
        let u : Val T := fun i => if i ∈ d.slots then v i else w i
        have hu : d.slots.map u = d.slots.map v :=
          List.map_congr_left (fun i hi => by simp [u,hi])
        have hv : ∀ i ∈ inputs ds, u i = w i := by
          intro i hi
          have no : i ∉ d.slots := fun mem => disj i mem i hi rfl
          simp [u,no]
        refine ⟨u, ?_, by rw [List.map_append,hu,List.map_congr_left hv]⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | m
        · rwa [hu]
        · have eq : e.slots.map u = e.slots.map w :=
            List.map_congr_left (fun i hi => hv i (List.mem_flatMap.mpr ⟨e,m,hi⟩))
          rw [eq]
          exact ok e m
    · rintro ⟨v,ok,rfl⟩
      rw [List.map_append]
      exact .prod (ok d (by simp)) ((ih nd₂ _).mpr ⟨v,fun e h => ok e (by simp [h]),rfl⟩)

private def word : List T → TupleExpr T
  | [] => .eps
  | a :: w => .merge (.prod (.lit a) (word w))

private theorem word_arity (w : List T) : (word w).arity = 1 := by
  induction w <;> simp_all [word, TupleExpr.arity]

private theorem word_iff (w : List T) (g : Interface T) (ws : Tuple T) :
    g.Yields (word w) ws ↔ ws = [w] := by
  induction w generalizing ws with
  | nil =>
    constructor
    · intro t; cases t; rfl
    · rintro rfl; exact .eps
  | cons x w ih =>
    constructor
    · intro t
      cases t with
      | @merge e a b rest m =>
        have eq : a :: b :: rest = [[x],w] := by
          generalize eq : a :: b :: rest = us at *
          cases m with
          | prod l r =>
            cases l
            rw [(ih _).mp r]
            rfl
        cases eq
        rfl
    · rintro rfl
      exact .merge (x := [x]) (y := w) (zs := []) (.prod .lit ((ih _).mpr rfl))

private def consts : Tuple T → TupleExpr T
  | [] => .drop .eps
  | w :: ws => .prod (word w) (consts ws)

private theorem consts_arity (ws : Tuple T) : (consts ws).arity = ws.length := by
  induction ws <;> simp_all [consts, TupleExpr.arity, word_arity, Nat.add_comm]

private theorem consts_iff (ws : Tuple T) (g : Interface T) (us : Tuple T) :
    g.Yields (consts ws) us ↔ us = ws := by
  induction ws generalizing us with
  | nil =>
    constructor
    · intro t
      cases t with
      | drop h => cases h; rfl
    · rintro rfl; exact .drop .eps
  | cons w ws ih =>
    constructor
    · intro t
      cases t with
      | prod l r =>
        rw [(word_iff _ _ _).mp l,(ih _).mp r]
        rfl
    · rintro rfl
      exact .prod (u := [w]) ((word_iff _ _ _).mpr rfl) ((ih _).mpr rfl)

private def allAtoms (ds : List Daughter) (ws : Tuple T) : List (Atom T) :=
  (inputs ds).map Sum.inl ++ ws.map Sum.inr

private theorem collected (ds : List Daughter) (nd : (inputs ds).Nodup)
    (ws : Tuple T) (g : Interface T) :
    Encodes g (.prod (calls ds) (consts ws)) eval (Fits g ds)
      (splitAtoms (allAtoms ds ws)) := by
  refine ⟨by simp [TupleExpr.arity,calls_arity,consts_arity,splitAtoms,allAtoms],?_⟩
  intro us
  have ev (v : Val T) :
      (splitAtoms (allAtoms ds ws)).map (fun r => r.flatMap (eval v)) =
        (inputs ds).map v ++ ws := by
    simp [splitAtoms, allAtoms, Function.comp_def, eval]
  simp only [ev]
  constructor
  · intro d
    cases d with
    | prod l r =>
      obtain ⟨v,hv,h⟩ := (calls_iff ds nd g _).mp l
      exact ⟨v,hv, by rw [h,(consts_iff _ _ _).mp r]⟩
  · rintro ⟨v,hv,rfl⟩
    exact .prod ((calls_iff _ nd _ _).mpr ⟨_,hv,rfl⟩) ((consts_iff _ _ _).mpr rfl)

private def literals (r : List (Atom T)) := r.filterMap Sum.getRight?

private theorem partition (r : List (Atom T)) :
    ((mentions r).map Sum.inl ++ (literals r).map Sum.inr).Perm r := by
  induction r with
  | nil => exact .nil
  | cons a r ih =>
    cases a with
    | inl x => exact .cons _ ih
    | inr w =>
      have mov (xs ys : List (Atom T)) (x : Atom T) :
          (xs ++ x :: ys).Perm (x :: (xs ++ ys)) := by
        induction xs with
        | nil => exact .refl _
        | cons a xs ih' =>
          exact (List.Perm.cons a ih').trans (.swap x a _)
      exact (mov _ _ _).trans (.cons _ ih)

private def pad (out : Rows T) : Rows T := out.map (fun r => .inr [] :: r)

private theorem padded (out : Rows T) :
    mentions (pad out).flatten = mentions out.flatten := by
  induction out with
  | nil => rfl
  | cons r out ih =>
    simp [pad,mentions] at ih ⊢
    exact ih

private theorem linear_all {ds : List Daughter} {out : Rows T} (lin : Linear ds out) :
    ∃ unused, (allAtoms ds (literals (pad out).flatten)).Perm (unused ++ (pad out).flatten) := by
  obtain ⟨_,extra,h⟩ := lin
  rw [← padded] at h
  have hp := (h.map (Sum.inl (β := List T))).append_right
    ((literals (pad out).flatten).map Sum.inr)
  rw [List.map_append,List.append_assoc] at hp
  exact ⟨_,hp.trans ((partition _).append_left _)⟩

/-- Every conventional linear MCFG production admits a tuple-expression
right-hand side with exactly its ordinary semantics, uniformly in the
ambient grammar. Therefore the MCFL lower bound on this representation
does not rely on a bound on the number of children or on fixed fan-out. -/
theorem compile_production (ds : List Daughter) (out : Rows T) (lin : Linear ds out) :
    ∃ rhs : TupleExpr T, rhs.arity = out.length ∧ ∀ (g : Interface T) (ws : Tuple T),
      g.Yields rhs ws ↔ ∃ v, Fits g ds v ∧ ws = out.map (fun r => r.flatMap (eval v)) := by
  let cs := literals (pad out).flatten
  have ne : ∀ r ∈ pad out, r ≠ [] := by
    intro r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    simp
  obtain ⟨rhs,h⟩ := route _ _ (linear_all lin) ne T (.prod (calls ds) (consts cs))
  have enc (g : Interface T) := h g eval (Fits g ds) (collected ds lin.1 cs g)
  refine ⟨rhs, by simpa [pad] using (enc ⟨fun _ _ => False⟩).1, ?_⟩
  intro g ws
  simpa [pad, Function.comp_def, eval] using (enc g).2 ws

def Valid (g : MCFG T) (ds : List Daughter) (v : Val T) : Prop :=
  ∀ d ∈ ds, g.Yields (.call d.name d.slots.length) (d.slots.map v)

theorem compile_rule (ds : List Daughter) (out : Rows T) (lin : Linear ds out) :
    ∃ rhs : TupleExpr T, rhs.arity = out.length ∧ ∀ (g : MCFG T) (ws : Tuple T),
      g.Yields rhs ws ↔ ∃ v, Valid g ds v ∧ ws = out.map (fun r => r.flatMap (eval v)) := by
  obtain ⟨rhs,ar,spec⟩ := compile_production ds out lin
  exact ⟨rhs,ar,fun g ws =>
    by simpa only [Fits,Valid,Interface.of_iff] using spec (Interface.ofMCFG g) ws⟩

/-- A conventional linear MCFG rule. Each nonterminal is identified by its
name and arity. Distinct arities on the same name count as distinct symbols. -/
structure Production (T : Type) where
  lhs : Nat
  daughters : List Daughter
  output : Rows T
  linear : Linear daughters output

structure Grammar (T : Type) where
  start : Nat
  rules : List (Production T)

namespace Grammar

inductive Derives (g : Grammar T) : Nat → Tuple T → Prop where
  | rule {p : Production T} (v : Val T) (mem : p ∈ g.rules)
      (children : ∀ d ∈ p.daughters, Derives g d.name (d.slots.map v)) :
      Derives g p.lhs (p.output.map fun r => r.flatMap (eval v))

def Generates (g : Grammar T) (w : List T) := g.Derives g.start [w]

private noncomputable def rhs (p : Production T) : TupleExpr T :=
  Classical.choose (compile_production p.daughters p.output p.linear)

private theorem rhs_spec (p : Production T) :
    (rhs p).arity = p.output.length ∧ ∀ (i : Interface T) (ws : Tuple T),
      i.Yields (rhs p) ws ↔ ∃ v, Fits i p.daughters v ∧
        ws = p.output.map (fun r => r.flatMap (eval v)) :=
  Classical.choose_spec (compile_production p.daughters p.output p.linear)

/-- The finite rule translation uses classical choice on the existence
theorem. There is no use of this choice in executable parsers. -/
noncomputable def translate (g : Grammar T) : MCFG T :=
  ⟨g.start, g.rules.map (fun p => (p.lhs, rhs p))⟩

theorem forward {g : Grammar T} {x : Nat} {ws : Tuple T} (d : g.Derives x ws) :
    g.translate.Yields (.call x ws.length) ws := by
  induction d with
  | @rule p v mem _ ih =>
    have eq : (p.output.map (fun r => r.flatMap (eval v))).length = (rhs p).arity := by
      rw [List.length_map, (rhs_spec p).1]
    rw [eq]
    refine .call (List.mem_map.mpr ⟨p,mem,rfl⟩) (Interface.of_iff.mp ?_)
    refine ((rhs_spec p).2 _ _).mpr ⟨v,?_,rfl⟩
    intro y m
    exact .call (List.length_map ..) (ih y m)

private theorem backward_aux {g : Grammar T} {e : TupleExpr T} {ws : Tuple T}
    (d : g.translate.Yields e ws) : Interface.Yields ⟨g.Derives⟩ e ws := by
  induction d with
  | eps => exact .eps
  | lit => exact .lit
  | @call x r us h t ih =>
    obtain ⟨p,m,he⟩ := List.mem_map.mp h
    cases he
    refine .call t.length ?_
    obtain ⟨v,ok,rfl⟩ := ((rhs_spec p).2 _ _).mp ih
    apply Derives.rule v m
    intro y my
    cases ok y my with
    | call _ valid => exact valid
  | prod _ _ l r => exact .prod l r
  | swap _ ih => exact .swap ih
  | rot _ ih => exact .rot ih
  | merge _ ih => exact .merge ih
  | drop _ ih => exact .drop ih

theorem backward {g : Grammar T} {x k : Nat} {ws : Tuple T}
    (d : g.translate.Yields (.call x k) ws) : g.Derives x ws := by
  cases backward_aux d with
  | call _ valid => exact valid

theorem translated_iff (g : Grammar T) (w : List T) :
    g.translate.Generates w ↔ g.Generates w :=
  ⟨fun d => backward d, fun d => forward d⟩

end Grammar
end CM.Linearization
