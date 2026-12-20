import CM.Indexed

/-!
# Locally constrained finite attributes

Each nonterminal has its own two attribute sorts. A guard on a production
can relate the attributes of the parent to all of the child attributes and
to each other. A child carries exactly the same pair at its definition and
its use. This is a relational semantics. It needs no evaluation order or
assumption of a unique solution to the equations.

The finite enumeration is used only to establish an ordinary IG witness.
No enumeration of derivations, stacks, input strings or payloads is needed.
-/
namespace CM.IG.Attr

structure Signature (N : Type) where
  Inh : N → Type
  Syn : N → Type
  values : (x : N) → List (Inh x × Syn x)
  all : ∀ x a, a ∈ values x

variable {N F T : Type}

abbrev Signature.Node (D : Signature N) := (x : N) × (D.Inh x × D.Syn x)

/-- Rename nonterminals without changing terminals, flags or the rule kind. -/
def renameForm {X Y : Type} (f : X → Y) (rhs : Form X T) : Form Y T :=
  rhs.map (Sum.map f id)

def renameRule {X Y : Type} (f : X → Y) : Rule X F T → Rule Y F T
  | .copy x rhs => .copy (f x) (renameForm f rhs)
  | .push x y j => .push (f x) (f y) j
  | .pop x j rhs => .pop (f x) j (renameForm f rhs)

variable (g : Grammar N F T) (D : Signature N)

abbrev eraseRule : Rule D.Node F T → Rule N F T := renameRule Sigma.fst

variable (allow : Rule D.Node F T → Bool)
variable (accept : D.Inh g.start × D.Syn g.start → Bool)

mutual
  /-- A step must be licensed by the original grammar and satisfy the
  local equations. Each branch inherits its own copy of the index stack. -/
  inductive Derives : D.Node → List F → List T → Prop where
    | copy {x rhs s w} (mem : .copy x.1 (renameForm Sigma.fst rhs) ∈ g.rules)
        (ok : allow (.copy x rhs) = true) (children : Expands s rhs w) :
        Derives x s w
    | push {x y f s w} (mem : .push x.1 y.1 f ∈ g.rules)
        (ok : allow (.push x y f) = true) (child : Derives y (f :: s) w) :
        Derives x s w
    | pop {x f rhs s w} (mem : .pop x.1 f (renameForm Sigma.fst rhs) ∈ g.rules)
        (ok : allow (.pop x f rhs) = true) (children : Expands s rhs w) :
        Derives x (f :: s) w
  inductive Expands : List F → Form D.Node T → List T → Prop where
    | nil {s} : Expands s [] []
    | terminal {t rhs s w} (rest : Expands s rhs w) :
        Expands s (.inr t :: rhs) (t :: w)
    | child {x rhs s u w} (child : Derives x s u) (rest : Expands s rhs w) :
        Expands s (.inl x :: rhs) (u ++ w)
end

def Generates (w : List T) : Prop :=
  ∃ a, accept a = true ∧ Derives g D allow ⟨g.start,a⟩ [] w

/-- An accepting annotation does not create any new underlying derivation. -/
theorem erase {x s w} (h : Derives g D allow x s w) : g.Derives x.1 s w := by
  refine Derives.rec
    (motive_1 := fun a t v _ => g.Derives a.1 t v)
    (motive_2 := fun t ys v _ => g.Expands t (renameForm Sigma.fst ys) v)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ mem _ _ ih; exact .copy mem ih
  · intro _ _ _ _ _ mem _ _ ih; exact .push mem ih
  · intro _ _ _ _ _ mem _ _ ih; exact .pop mem ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

theorem refines {w} (h : Generates g D allow accept w) : g.Generates w := by
  obtain ⟨_, _, d⟩ := h
  exact erase g D allow d

private def nodes (x : N) : List D.Node := (D.values x).map (Sigma.mk x)

private theorem nodes_iff (x : N) (y : D.Node) : y ∈ nodes D x ↔ y.1 = x := by
  constructor
  · intro h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl
  · intro h
    subst x
    exact List.mem_map_of_mem (f := Sigma.mk y.1) (D.all _ y.2)

private def pairWith {A B C : Type} (xs : List A) (ys : List B) (f : A → B → C) : List C :=
  xs.flatMap fun a => ys.map (f a)

private theorem pairWith_iff {A B C : Type} {xs : List A} {ys : List B} {f : A → B → C}
    {z : C} : z ∈ pairWith xs ys f ↔ ∃ a ∈ xs, ∃ b ∈ ys, f a b = z := by
  simp only [pairWith, List.mem_flatMap, List.mem_map]

/-- One independent choice of a finite attribute pair at each occurrence. -/
private def forms : Form N T → List (Form D.Node T)
  | [] => [[]]
  | .inr t :: ys => (forms ys).map (List.cons (.inr t))
  | .inl x :: ys => pairWith (nodes D x) (forms ys) (fun a => List.cons (.inl a))

private theorem forms_iff (rhs : Form N T) (zs : Form D.Node T) :
    zs ∈ forms D rhs ↔ renameForm Sigma.fst zs = rhs := by
  induction rhs generalizing zs with
  | nil => simp [forms, renameForm]
  | cons y ys ih =>
    cases y with
    | inr t =>
      rw [forms, List.mem_map]
      constructor
      · rintro ⟨ts,mem,rfl⟩
        exact congrArg (List.cons (.inr t)) ((ih ts).mp mem)
      · rintro h
        cases zs with
        | nil => contradiction
        | cons a ts =>
          cases a with
          | inl => cases (List.cons.inj h).1
          | inr u =>
            obtain ⟨e,r⟩ := List.cons.inj h
            cases Sum.inr.inj e
            exact ⟨_,(ih _).mpr r,rfl⟩
    | inl x =>
      rw [forms, pairWith_iff]
      constructor
      · rintro ⟨a,ha,ts,mem,rfl⟩
        change .inl a.1 :: renameForm Sigma.fst ts = _
        rw [(nodes_iff _ _ _).mp ha,(ih ts).mp mem]
      · intro h
        cases zs with
        | nil => contradiction
        | cons a ts =>
          cases a with
          | inr => cases (List.cons.inj h).1
          | inl v =>
            obtain ⟨e,r⟩ := List.cons.inj h
            exact ⟨_,(nodes_iff _ _ _).mpr (Sum.inl.inj e),_,(ih _).mpr r,rfl⟩

private def annotations : Rule N F T → List (Rule D.Node F T)
  | .copy x rhs => pairWith (nodes D x) (forms D rhs) .copy
  | .push x y f => pairWith (nodes D x) (nodes D y) (fun a b => .push a b f)
  | .pop x f rhs => pairWith (nodes D x) (forms D rhs) (fun a ys => .pop a f ys)

private theorem annotations_iff (r : Rule N F T) (z : Rule D.Node F T) :
    z ∈ annotations D r ↔ eraseRule D z = r := by
  cases r <;> cases z <;>
    simp [annotations, pairWith_iff, nodes_iff, forms_iff, eraseRule, renameRule]
  · constructor
    · rintro ⟨a,ha,b,hb,rfl,rfl,rfl⟩
      exact ⟨ha,hb,rfl⟩
    · rintro ⟨ha,hb,rfl⟩
      exact ⟨_,ha,_,hb,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨a,ha,b,hb,rfl,rfl,rfl⟩
      exact ⟨ha,rfl,hb⟩
    · rintro ⟨ha,rfl,hb⟩
      exact ⟨_,ha,_,hb,rfl,rfl,rfl⟩

/-- Fresh start symbol with one outgoing rule per accepted root value.
The other productions are obtained by nonterminal splitting. Neither
the terminal alphabet nor the index alphabet changes. -/
def compile : Grammar (Option D.Node) F T where
  start := none
  rules :=
    ((D.values g.start).filter accept).map
      (fun a => .copy none [.inl (some ⟨g.start,a⟩)]) ++
    ((g.rules.flatMap (annotations D)).filter allow).map (renameRule some)

private theorem mem_iff (z : Rule (Option D.Node) F T) :
    z ∈ (compile g D allow accept).rules ↔
      (∃ a, accept a = true ∧ .copy none [.inl (some ⟨g.start,a⟩)] = z) ∨
      (∃ r, (eraseRule D r ∈ g.rules ∧ allow r = true) ∧ renameRule some r = z) := by
  simp [compile, List.mem_map, List.mem_filter, D.all, List.mem_flatMap, annotations_iff]

private theorem lift_mem {r : Rule D.Node F T} (base : eraseRule D r ∈ g.rules)
    (ok : allow r = true) :
    renameRule some r ∈ (compile g D allow accept).rules :=
  (mem_iff g D allow accept _).mpr (.inr ⟨r,⟨base,ok⟩,rfl⟩)

theorem lift {x s w} (h : Derives g D allow x s w) :
    (compile g D allow accept).Derives (some x) s w := by
  let p := compile g D allow accept
  refine Derives.rec
    (motive_1 := fun a t v _ => p.Derives (some a) t v)
    (motive_2 := fun t ys v _ => p.Expands t (renameForm some ys) v)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s w mem ok _ ih
    exact .copy (lift_mem g D allow accept (r := .copy x rhs) mem ok) ih
  · intro x y f s w mem ok _ ih
    exact .push (lift_mem g D allow accept (r := .push x y f) mem ok) ih
  · intro x f rhs s w mem ok _ ih
    exact .pop (lift_mem g D allow accept (r := .pop x f rhs) mem ok) ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

theorem recover {x s w} (h : (compile g D allow accept).Derives (some x) s w) :
    Derives g D allow x s w := by
  refine Grammar.Derives.rec
    (motive_1 := fun a t v _ => ∀ y, a = some y → Derives g D allow y t v)
    (motive_2 := fun t ys v _ =>
      ∀ zs, ys = renameForm some zs → Expands g D allow t zs v)
    ?_ ?_ ?_ ?_ ?_ ?_ h x rfl
  · rintro _ rhs s w mem _ ih x rfl
    rcases (mem_iff g D allow accept _).mp mem with ⟨_, _, bad⟩ | ⟨r,⟨hr,ok⟩,e⟩
    · cases (Rule.copy.inj bad).1
    cases r with
    | copy a zs =>
      obtain ⟨ex,rfl⟩ := Rule.copy.inj e
      cases Option.some.inj ex
      exact .copy hr ok (ih zs rfl)
    | push | pop => contradiction
  · rintro _ y f s w mem _ ih x rfl
    rcases (mem_iff g D allow accept _).mp mem with ⟨_, _, bad⟩ | ⟨r,⟨hr,ok⟩,e⟩
    · contradiction
    cases r with
    | push a b j =>
      obtain ⟨ex,rfl,rfl⟩ := Rule.push.inj e
      cases Option.some.inj ex
      exact .push hr ok (ih b rfl)
    | copy | pop => contradiction
  · rintro _ f rhs s w mem _ ih x rfl
    rcases (mem_iff g D allow accept _).mp mem with ⟨_, _, bad⟩ | ⟨r,⟨hr,ok⟩,e⟩
    · contradiction
    cases r with
    | pop a j zs =>
      obtain ⟨ex,rfl,rfl⟩ := Rule.pop.inj e
      cases Option.some.inj ex
      exact .pop hr ok (ih zs rfl)
    | copy | push => contradiction
  · rintro s (_ | ⟨_,_⟩) e
    · exact .nil
    · contradiction
  · rintro t rhs s w _ ih (_ | ⟨a,as⟩) e
    · contradiction
    cases a with
    | inl => cases (List.cons.inj e).1
    | inr c =>
      obtain ⟨h,r⟩ := List.cons.inj e
      have eq : t = c := Sum.inr.inj h
      subst c
      exact .terminal (ih as r)
  · rintro x rhs s u w _ _ l r (_ | ⟨a,as⟩) e
    · contradiction
    cases a with
    | inr => cases (List.cons.inj e).1
    | inl y =>
      obtain ⟨h,hr⟩ := List.cons.inj e
      exact .child (l y (Sum.inl.inj h)) (r as hr)

/-- Both directions of the local-elimination theorem. Every index stack
can be used as a context, including unbounded stacks copied to siblings. -/
theorem derives_iff (x : D.Node) (s : List F) (w : List T) :
    (compile g D allow accept).Derives (some x) s w ↔ Derives g D allow x s w :=
  ⟨recover g D allow accept, lift g D allow accept⟩

theorem compile_iff (w : List T) :
    (compile g D allow accept).Generates w ↔ Generates g D allow accept w := by
  constructor
  · intro h
    change (compile g D allow accept).Derives none [] w at h
    cases h with
    | copy mem children =>
      rcases (mem_iff g D allow accept _).mp mem with ⟨a, ok, eq⟩ | ⟨r,_,bad⟩
      · cases (Rule.copy.inj eq).2
        cases children with
        | child d tail =>
          cases tail
          exact ⟨a,ok,by simpa using recover g D allow accept d⟩
      · cases r <;> simp [renameRule] at bad
    | push mem _ =>
      rcases (mem_iff g D allow accept _).mp mem with ⟨_, _, bad⟩ | ⟨r,_,bad⟩
      · contradiction
      · cases r <;> simp [renameRule] at bad
  · rintro ⟨a,ok,d⟩
    have first : Rule.copy none [.inl (some ⟨g.start,a⟩)] ∈ (compile g D allow accept).rules :=
      (mem_iff g D allow accept _).mpr (.inl ⟨a,ok,rfl⟩)
    have step := Grammar.Derives.copy (g := compile g D allow accept) first
      (.child (lift g D allow accept d) .nil)
    simpa [Grammar.Generates,show (compile g D allow accept).start = none from rfl] using step

theorem conservative :
    ∃ p : Grammar (Option D.Node) F T, ∀ w, p.Generates w ↔ Generates g D allow accept w :=
  ⟨compile g D allow accept, compile_iff g D allow accept⟩

/-- Separately enumerable sorts give a signature without requiring the
grammar author to enumerate the product at every call site. -/
def Signature.ofLists (I S : N → Type)
    (ins : (x : N) → List (I x)) (outs : (x : N) → List (S x))
    (hi : ∀ x a, a ∈ ins x) (ho : ∀ x b, b ∈ outs x) : Signature N where
  Inh := I
  Syn := S
  values x := (ins x).flatMap fun a => (outs x).map fun b => (a,b)
  all x p := List.mem_flatMap.mpr ⟨p.1,hi x _,List.mem_map_of_mem (ho x p.2)⟩

private theorem project_back (tag : N → D.Node) (h : ∀ x, (tag x).1 = x)
    (xs : Form N T) : renameForm Sigma.fst (renameForm tag xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | inl x =>
      change .inl (tag x).1 :: renameForm Sigma.fst (renameForm tag xs) = _
      rw [h,ih]
    | inr t => exact congrArg (List.cons (.inr t)) ih

/-- When the constraints are vacuous and every pair type is inhabited,
ordinary IG derivations embed by assigning fixed values at all nodes. -/
theorem unrestricted_iff (label : (x : N) → D.Inh x × D.Syn x) (w : List T) :
    Generates g D (fun _ => true) (fun _ => true) w ↔ g.Generates w := by
  refine ⟨refines g D _ _, ?_⟩
  intro h
  let tag : N → D.Node := fun x => ⟨x,label x⟩
  refine ⟨label g.start,rfl,?_⟩
  refine Grammar.Derives.rec
    (motive_1 := fun a s v _ => Derives g D (fun _ => true) (tag a) s v)
    (motive_2 := fun s rhs v _ => Expands g D (fun _ => true) s (renameForm tag rhs) v)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s w mem _ ih
    refine .copy ?_ rfl ih
    rw [project_back D tag (by intro; rfl)]
    exact mem
  · intro x y f s w mem _ ih; exact .push mem rfl ih
  · intro x f rhs s w mem _ ih
    refine .pop ?_ rfl ih
    rw [project_back D tag (by intro; rfl)]
    exact mem
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

end CM.IG.Attr
