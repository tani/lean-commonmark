import CM.Ext.Look

/-!
# Regular predicates on the complete current stack

The finite automaton reads indices from bottom to top. A rule tests the
stack before firing, including the top index for a pop. The compiler
stores the state for the current stack on the nonterminal and the state
for the suffix below each index on the index itself. Popping a frame
therefore restores the previous state even for noninjective transitions.
Every child of a copying rule gets the same snapshot.
-/
namespace CM.IG.StackTest

variable {N F T Q : Type}
variable (g : Grammar N F T) (m : Look.DFA Q F) (allow : Look.Guard N F T Q)

mutual
  inductive Derives : N → List F → List T → Prop where
    | copy {x rhs s w} (mem : .copy x rhs ∈ g.rules)
        (ok : allow (.copy x rhs) (m.run s) = true)
        (children : Expands s rhs w) : Derives x s w
    | push {x y f s w} (mem : .push x y f ∈ g.rules)
        (ok : allow (.push x y f) (m.run s) = true)
        (child : Derives y (f :: s) w) : Derives x s w
    | pop {x f rhs s w} (mem : .pop x f rhs ∈ g.rules)
        (ok : allow (.pop x f rhs) (m.run (f :: s)) = true)
        (children : Expands s rhs w) : Derives x (f :: s) w
  inductive Expands : List F → Form N T → List T → Prop where
    | nil {s} : Expands s [] []
    | terminal {t rhs s w} (rest : Expands s rhs w) :
        Expands s (.inr t :: rhs) (t :: w)
    | child {x rhs s u w} (child : Derives x s u) (rest : Expands s rhs w) :
        Expands s (.inl x :: rhs) (u ++ w)
end

def Generates (w : List T) : Prop := Derives g m allow g.start [] w

def annotate : List F → List (F × Q)
  | [] => []
  | f :: tail => (f,m.run tail) :: annotate tail

def tagForm (q : Q) (rhs : Form N T) : Form (N × Q) T :=
  rhs.map (Sum.map (fun x => (x,q)) id)

/-- The state parameter describes the shorter stack of a push/pop, or
the unchanged stack of a copy. -/
def decorate (q : Q) : Rule N F T → Rule (N × Q) (F × Q) T
  | .copy x rhs => .copy (x,q) (tagForm q rhs)
  | .push x y f => .push (x,q) (y,m.step f q) (f,q)
  | .pop x f rhs => .pop (x,m.step f q) (f,q) (tagForm q rhs)

def before (q : Q) : Rule N F T → Q
  | .pop _ f _ => m.step f q
  | _ => q

def compile : Grammar (N × Q) (F × Q) T where
  start := (g.start,m.eof)
  rules := m.states.flatMap fun q =>
    (g.rules.filter fun r => allow r (before m q r)).map (decorate m q)

private theorem mem_iff (z : Rule (N × Q) (F × Q) T) :
    z ∈ (compile g m allow).rules ↔
    ∃ q r, (r ∈ g.rules ∧ allow r (before m q r) = true) ∧ decorate m q r = z := by
  simp [compile, List.mem_flatMap, List.mem_map, List.mem_filter, m.all]

private theorem mem {r : Rule N F T} (q : Q) (h : r ∈ g.rules)
    (ok : allow r (before m q r) = true) :
    decorate m q r ∈ (compile g m allow).rules :=
  (mem_iff g m allow _).mpr ⟨q,r,⟨h,ok⟩,rfl⟩

theorem lift {x s w} (d : Derives g m allow x s w) :
    (compile g m allow).Derives (x,m.run s) (annotate m s) w := by
  let p := compile g m allow
  refine Derives.rec
    (motive_1 := fun a t v _ => p.Derives (a,m.run t) (annotate m t) v)
    (motive_2 := fun t ys v _ => p.Expands (annotate m t) (tagForm (m.run t) ys) v)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s w h ok _ ih
    exact .copy (mem g m allow (m.run s) h ok) ih
  · intro x y f s w h ok _ ih
    exact .push (mem g m allow (m.run s) h ok) ih
  · intro x f rhs s w h ok _ ih
    exact .pop (mem g m allow (m.run s) h ok) ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

theorem recover {x s w} (d : (compile g m allow).Derives (x,m.run s) (annotate m s) w) :
    Derives g m allow x s w := by
  refine Grammar.Derives.rec
    (motive_1 := fun a t v _ => ∀ ys, t = annotate m ys → a.2 = m.run ys →
      Derives g m allow a.1 ys v)
    (motive_2 := fun t rhs v _ => ∀ ys zs, t = annotate m ys →
      rhs = tagForm (m.run ys) zs → Expands g m allow ys zs v)
    ?_ ?_ ?_ ?_ ?_ ?_ d s rfl rfl
  · intro x rhs t w h _ ih ys et eq
    obtain ⟨q,r,⟨hr,ok⟩,e⟩ := (mem_iff g m allow _).mp h
    cases r with
    | copy a zs =>
      obtain ⟨rfl,rfl⟩ := Rule.copy.inj e
      change q = m.run ys at eq
      subst q
      exact .copy hr ok (ih ys zs et rfl)
    | push | pop => contradiction
  · intro x y f t w h _ ih ys et eq
    obtain ⟨q,r,⟨hr,ok⟩,e⟩ := (mem_iff g m allow _).mp h
    cases r with
    | push a b j =>
      obtain ⟨rfl,rfl,rfl⟩ := Rule.push.inj e
      change q = m.run ys at eq
      subst q t
      exact .push hr ok (ih (j :: ys) (by rw [annotate]) rfl)
    | copy | pop => contradiction
  · intro x f rhs t w h _ ih ys et _
    obtain ⟨q,r,⟨hr,ok⟩,e⟩ := (mem_iff g m allow _).mp h
    cases r with
    | pop a j zs =>
      obtain ⟨rfl,rfl,rfl⟩ := Rule.pop.inj e
      cases ys with
      | nil => contradiction
      | cons b bs =>
        rw [annotate, List.cons.injEq, Prod.mk.injEq] at et
        obtain ⟨⟨rfl, eq⟩,tail⟩ := et
        subst q
        exact .pop hr ok (ih bs zs tail rfl)
    | copy | push => contradiction
  · rintro t ys (_ | ⟨_,_⟩) _ e
    · exact .nil
    · contradiction
  · rintro t rhs s w _ ih ys (_ | ⟨a,zs⟩) es e
    · contradiction
    cases a with
    | inl => cases (List.cons.inj e).1
    | inr c =>
      obtain ⟨h,r⟩ := List.cons.inj e
      have eq : t = c := Sum.inr.inj h
      subst c
      exact .terminal (ih ys zs es r)
  · rintro x rhs s u w _ _ l r ys (_ | ⟨a,zs⟩) es e
    · contradiction
    cases a with
    | inr => cases (List.cons.inj e).1
    | inl y =>
      obtain ⟨h,hr⟩ := List.cons.inj e
      have eq : x = (y,m.run ys) := Sum.inl.inj h
      subst x
      exact .child (l ys es rfl) (r ys zs es hr)

theorem derives_iff (x : N) (s : List F) (w : List T) :
    (compile g m allow).Derives (x,m.run s) (annotate m s) w ↔ Derives g m allow x s w :=
  ⟨recover g m allow, lift g m allow⟩

theorem compile_iff (w : List T) :
    (compile g m allow).Generates w ↔ Generates g m allow w :=
  derives_iff g m allow g.start [] w

theorem conservative :
    ∃ p : Grammar (N × Q) (F × Q) T, ∀ w, p.Generates w ↔ Generates g m allow w :=
  ⟨compile g m allow, compile_iff g m allow⟩

theorem refines {w} (h : Generates g m allow w) : g.Generates w := by
  refine Derives.rec
    (motive_1 := fun a t v _ => g.Derives a t v)
    (motive_2 := fun t ys v _ => g.Expands t ys v)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ mem _ _ ih; exact .copy mem ih
  · intro _ _ _ _ _ mem _ _ ih; exact .push mem ih
  · intro _ _ _ _ _ mem _ _ ih; exact .pop mem ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

theorem unguarded_iff (w : List T) :
    Generates g m (fun _ _ => true) w ↔ g.Generates w := by
  refine ⟨refines g m _,?_⟩
  intro d
  refine Grammar.Derives.rec
    (motive_1 := fun x s v _ => Derives g m (fun _ _ => true) x s v)
    (motive_2 := fun s rhs v _ => Expands g m (fun _ _ => true) s rhs v)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro _ _ _ _ mem _ ih; exact .copy mem rfl ih
  · intro _ _ _ _ _ mem _ ih; exact .push mem rfl ih
  · intro _ _ _ _ _ mem _ ih; exact .pop mem rfl ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

end CM.IG.StackTest
