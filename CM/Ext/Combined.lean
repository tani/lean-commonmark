import CM.Ext.StackTest
import CM.Ext.Guard

/-!
# Joint tests of the current stack and remaining input

A single test at each node may choose a suffix predicate based on the
finite state of the current index stack. Both observations concern the
same derivation. In particular, a pop still sees the top index and a
child sees the yields of later siblings as part of its continuation.

First eliminate the stack observation. The left-hand side of each
decorated rule records the state before that rule fires. We can therefore
choose the corresponding suffix predicate statically. This step imposes
no regularity assumption on suffix predicates. Their separate elimination
requires a finite implementation as in the suffix guard DSL.
-/
namespace CM.IG.Combined

open StackTest (annotate tagForm decorate before)

variable {N F T Q : Type}
variable (g : Grammar N F T) (m : Look.DFA Q F)
    (allow : Rule N F T → Q → List T → Bool)

mutual
  inductive Derives : N → List F → List T → List T → Prop where
    | copy {x rhs s w z} (mem : .copy x rhs ∈ g.rules)
        (ok : allow (.copy x rhs) (m.run s) (w ++ z) = true)
        (children : Expands s rhs w z) : Derives x s w z
    | push {x y f s w z} (mem : .push x y f ∈ g.rules)
        (ok : allow (.push x y f) (m.run s) (w ++ z) = true)
        (child : Derives y (f :: s) w z) : Derives x s w z
    | pop {x f rhs s w z} (mem : .pop x f rhs ∈ g.rules)
        (ok : allow (.pop x f rhs) (m.run (f :: s)) (w ++ z) = true)
        (children : Expands s rhs w z) : Derives x (f :: s) w z

  inductive Expands : List F → Form N T → List T → List T → Prop where
    | nil {s z} : Expands s [] [] z
    | terminal {t rhs s w z} (rest : Expands s rhs w z) :
        Expands s (.inr t :: rhs) (t :: w) z
    | child {x rhs s u w z} (child : Derives x s u (w ++ z))
        (rest : Expands s rhs w z) : Expands s (.inl x :: rhs) (u ++ w) z
end

def Generates (w : List T) : Prop := Derives g m allow g.start [] w []

def eraseForm (rhs : Form (N × Q) T) : Form N T :=
  rhs.map (Sum.map Prod.fst id)

def eraseRule : Rule (N × Q) (F × Q) T → Rule N F T
  | .copy x rhs => .copy x.1 (eraseForm rhs)
  | .push x y f => .push x.1 y.1 f.1
  | .pop x f rhs => .pop x.1 f.1 (eraseForm rhs)

def state : Rule (N × Q) (F × Q) T → Q
  | .copy x _ | .push x _ _ | .pop x _ _ => x.2

/-- Works on both predicate syntax and its interpretation. -/
def liftTests {P : Type} (tests : Rule N F T → Q → P)
    (r : Rule (N × Q) (F × Q) T) : P :=
  tests (eraseRule r) (state r)

theorem eraseForm_tag (q : Q) (rhs : Form N T) :
    eraseForm (tagForm q rhs) = rhs := by
  induction rhs with
  | nil => rfl
  | cons a _ ih =>
    cases a <;> exact congrArg (List.cons _) ih

theorem lift_decorate {P : Type} (tests : Rule N F T → Q → P)
    (q : Q) (r : Rule N F T) :
    liftTests tests (decorate m q r) = tests r (before m q r) := by
  cases r <;> simp [liftTests, eraseRule, state, decorate, before, eraseForm_tag]

private abbrev base := StackTest.compile g m (fun _ _ => true)

private theorem mem_iff (r' : Rule (N × Q) (F × Q) T) :
    r' ∈ (base g m).rules ↔ ∃ q r, r ∈ g.rules ∧ decorate m q r = r' := by
  simp [base, StackTest.compile, List.mem_flatMap, List.mem_map, m.all]

private theorem mem {r : Rule N F T} (q : Q) (h : r ∈ g.rules) :
    decorate m q r ∈ (base g m).rules :=
  (mem_iff g m _).mpr ⟨q,r,h,rfl⟩

theorem lift {x s w z} (d : Derives g m allow x s w z) :
    Guard.Derives (base g m) (liftTests allow) (x,m.run s) (annotate m s) w z := by
  refine Derives.rec
    (motive_1 := fun a t v z _ =>
      Guard.Derives (base g m) (liftTests allow) (a,m.run t) (annotate m t) v z)
    (motive_2 := fun t ys v z _ =>
      Guard.Expands (base g m) (liftTests allow) (annotate m t) (tagForm (m.run t) ys) v z)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s w z h ok _ ih
    refine .copy (mem g m (m.run s) h) ?_ ih
    simpa only [liftTests, eraseRule, state, eraseForm_tag] using ok
  · intro x y f s w z h ok _ ih
    exact .push (mem g m (m.run s) h) ok ih
  · intro x f rhs s w z h ok _ ih
    refine .pop (mem g m (m.run s) h) ?_ ih
    simpa only [liftTests, eraseRule, state, eraseForm_tag] using ok
  · intro _ _; exact .nil
  · intro _ _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ _ l r; exact .child l r

theorem recover {x s w z}
    (d : Guard.Derives (base g m) (liftTests allow) (x,m.run s) (annotate m s) w z) :
    Derives g m allow x s w z := by
  refine Guard.Derives.rec
    (motive_1 := fun a t v z _ => ∀ ys, t = annotate m ys → a.2 = m.run ys →
      Derives g m allow a.1 ys v z)
    (motive_2 := fun t rhs v z _ => ∀ ys zs, t = annotate m ys →
      rhs = tagForm (m.run ys) zs → Expands g m allow ys zs v z)
    ?_ ?_ ?_ ?_ ?_ ?_ d s rfl rfl
  · intro x rhs t w z h ok _ ih ys et eq
    obtain ⟨q,r,hr,e⟩ := (mem_iff g m _).mp h
    rw [← e, lift_decorate] at ok
    cases r with
    | copy a zs =>
      obtain ⟨rfl,rfl⟩ := Rule.copy.inj e
      change q = m.run ys at eq
      subst q
      exact .copy hr ok (ih ys zs et rfl)
    | push | pop => contradiction
  · intro x y f t w z h ok _ ih ys et eq
    obtain ⟨q,r,hr,e⟩ := (mem_iff g m _).mp h
    rw [← e, lift_decorate] at ok
    cases r with
    | push a b j =>
      obtain ⟨rfl,rfl,rfl⟩ := Rule.push.inj e
      change q = m.run ys at eq
      subst q t
      exact .push hr ok (ih (j :: ys) (by rw [annotate]) rfl)
    | copy | pop => contradiction
  · intro x f rhs t w z h ok _ ih ys et _
    obtain ⟨q,r,hr,e⟩ := (mem_iff g m _).mp h
    rw [← e, lift_decorate] at ok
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
  · rintro t z ys (_ | ⟨_,_⟩) _ e
    · exact .nil
    · contradiction
  · rintro t rhs s w z _ ih ys (_ | ⟨a,zs⟩) es e
    · contradiction
    cases a with
    | inl => cases (List.cons.inj e).1
    | inr c =>
      obtain ⟨h,r⟩ := List.cons.inj e
      have eq : t = c := Sum.inr.inj h
      subst c
      exact .terminal (ih ys zs es r)
  · rintro x rhs s u w z _ _ l r ys (_ | ⟨a,zs⟩) es e
    · contradiction
    cases a with
    | inr => cases (List.cons.inj e).1
    | inl y =>
      obtain ⟨h,hr⟩ := List.cons.inj e
      have eq : x = (y,m.run ys) := Sum.inl.inj h
      subst x
      exact .child (l ys es rfl) (r ys zs es hr)

theorem derives_iff (x : N) (s : List F) (w z : List T) :
    Guard.Derives (StackTest.compile g m (fun _ _ => true)) (liftTests allow)
      (x,m.run s) (annotate m s) w z ↔ Derives g m allow x s w z :=
  ⟨recover g m allow, lift g m allow⟩

theorem compile_iff (w : List T) :
    Guard.Generates (StackTest.compile g m (fun _ _ => true)) (liftTests allow) w ↔
    Generates g m allow w :=
  derives_iff g m allow g.start [] w []

end CM.IG.Combined
