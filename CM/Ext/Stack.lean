import CM.Indexed

/-!
# Stack prefix replacement

A production A[p σ] → α[q σ] inspects a fixed finite prefix p and
replaces it by q. Every daughter receives the same resulting stack.
Empty prefixes give bulk push and pop. Setting q = p gives a read-only
stack guard. Each production specifies the two lists statically, yet the
untouched suffix σ has arbitrary length.

The target uses a finite list of ordinary Aho rules. A work state records
only the unexecuted instructions and the right-hand side. The compiler
can therefore share identical suffixes of programs. No count, predicate,
or evaluation function occurs in the target rules.
-/
namespace CM.IG.StackExt

structure Rule (N F T : Type) where
  lhs : N
  consume : List F
  produce : List F
  rhs : Form N T
  deriving DecidableEq, Repr

structure Grammar (N F T : Type) where
  start : N
  rules : List (Rule N F T)
  deriving Repr

inductive State (N F T : Type) where
  | entry (x : N)
  | work (remove addRev : List F) (rhs : Form N T)
  deriving DecidableEq, Repr

variable {N F T : Type}

namespace Rule

def copy (x : N) (rhs : Form N T) : Rule N F T := ⟨x, [], [], rhs⟩
def push (x : N) (p : List F) (rhs : Form N T) : Rule N F T := ⟨x, [], p, rhs⟩
def pop (x : N) (p : List F) (rhs : Form N T) : Rule N F T := ⟨x, p, [], rhs⟩
def peek (x : N) (p : List F) (rhs : Form N T) : Rule N F T := ⟨x, p, p, rhs⟩

end Rule

namespace Grammar
variable (g : Grammar N F T)

mutual
  inductive Derives : N → List F → List T → Prop where
    | replace {x p q rhs s w} (mem : ⟨x,p,q,rhs⟩ ∈ g.rules)
        (children : Expands (q ++ s) rhs w) : Derives x (p ++ s) w
  inductive Expands : List F → Form N T → List T → Prop where
    | nil {s} : Expands s [] []
    | terminal {t s rhs w} (rest : Expands s rhs w) : Expands s (.inr t :: rhs) (t :: w)
    | child {x s rhs u v} (child : Derives x s u) (rest : Expands s rhs v) :
        Expands s (.inl x :: rhs) (u ++ v)
end

def Generates (w : List T) := g.Derives g.start [] w

private def liftForm (rhs : Form N T) : Form (State N F T) T :=
  rhs.map (Sum.map State.entry id)

abbrev TargetRule (N F T : Type) := IG.Rule (State N F T) F T

private def adds (rhs : Form N T) : List F → List (TargetRule N F T)
  | [] => [.copy (.work [] [] rhs) (liftForm rhs)]
  | f :: fs => .push (.work [] (f :: fs) rhs) (.work [] fs rhs) f :: adds rhs fs

private def program (q : List F) (rhs : Form N T) : List F → List (TargetRule N F T)
  | [] => adds rhs q
  | f :: fs => .pop (.work (f :: fs) q rhs) f [.inl (.work fs q rhs)] :: program q rhs fs

private def code (r : Rule N F T) : List (TargetRule N F T) :=
  .copy (.entry r.lhs) [.inl (.work r.consume r.produce.reverse r.rhs)] ::
  program r.produce.reverse r.rhs r.consume

def compile : IG.Grammar (State N F T) F T :=
  ⟨.entry g.start, g.rules.flatMap code⟩

/-- Each source rule contributes its two fixed control steps and one rule
per inspected or inserted symbol, regardless of stack depth at runtime. -/
theorem compile_size :
    g.compile.rules.length =
      (g.rules.map fun r => r.consume.length + r.produce.length + 2).sum := by
  have ha (rhs : Form N T) (q : List F) : (adds rhs q).length = q.length + 1 := by
    induction q <;> simp [adds, *]
  have hp (rhs : Form N T) (q p : List F) :
      (program q rhs p).length = p.length + q.length + 1 := by
    induction p <;> simp [program, ha, *] <;> omega
  simp only [compile, List.length_flatMap, Function.comp_def, code,
    List.length_cons, hp, List.length_reverse]

/-! Forward simulation. -/

private theorem add_steps (q : List F) (s : List F) (rhs : Form N T) (w : List T)
    (mem : adds rhs q ⊆ g.compile.rules)
    (e : g.compile.Expands (q.reverse ++ s) (liftForm rhs) w) :
    g.compile.Derives (.work [] q rhs) s w := by
  induction q generalizing s with
  | nil => exact .copy (mem List.mem_cons_self) e
  | cons f fs ih =>
    refine .push (mem List.mem_cons_self) (ih (f :: s) ?_ ?_)
    · exact fun _ h => mem (List.mem_cons_of_mem _ h)
    · simpa using e

private theorem remove_steps (p q s : List F) (rhs : Form N T) (w : List T)
    (mem : program q rhs p ⊆ g.compile.rules)
    (e : g.compile.Expands (q.reverse ++ s) (liftForm rhs) w) :
    g.compile.Derives (.work p q rhs) (p ++ s) w := by
  induction p with
  | nil => exact g.add_steps q s rhs w mem e
  | cons f fs ih =>
    have h := ih (fun _ h => mem (List.mem_cons_of_mem _ h))
    exact .pop (mem List.mem_cons_self) (by simpa using IG.Grammar.Expands.child h .nil)

theorem complete {x : N} {s : List F} {w : List T} (h : g.Derives x s w) :
    g.compile.Derives (.entry x) s w := by
  refine Derives.rec
    (motive_1 := fun x s w _ => g.compile.Derives (.entry x) s w)
    (motive_2 := fun s rhs w _ => g.compile.Expands s (liftForm rhs) w)
    ?_ ?_ ?_ ?_ h
  · intro x p q rhs s w mem _ e
    have all : code (Rule.mk x p q rhs) ⊆ g.compile.rules :=
      fun _ h => List.mem_flatMap.mpr ⟨_,mem,h⟩
    have d := g.remove_steps p q.reverse s rhs w
      (fun _ h => all (List.mem_cons_of_mem _ h)) (by simpa)
    exact .copy (all List.mem_cons_self) (by simpa using IG.Grammar.Expands.child d .nil)
  · intro s; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ ih₁ ih₂; exact .child ih₁ ih₂

/-! Backward simulation. -/

private inductive Valid : TargetRule N F T → Prop where
  | enter {x p q rhs} (mem : ⟨x,p,q,rhs⟩ ∈ g.rules) :
      Valid (.copy (.entry x) [.inl (.work p q.reverse rhs)])
  | remove {f p q rhs} :
      Valid (.pop (.work (f :: p) q rhs) f [.inl (.work p q rhs)])
  | add {f q rhs} : Valid (.push (.work [] (f :: q) rhs) (.work [] q rhs) f)
  | exit {rhs} : Valid (.copy (.work [] [] rhs) (liftForm rhs))

private theorem validAdds {r rhs q} (h : r ∈ adds rhs q) : g.Valid r := by
  induction q with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact .exit
  | cons f fs ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · exact .add
    · exact ih hr

private theorem validProgram {r rhs p q} (h : r ∈ program q rhs p) : g.Valid r := by
  induction p with
  | nil => exact g.validAdds h
  | cons f p ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · exact .remove
    · exact ih hr

private theorem valid {r} (h : r ∈ g.compile.rules) : g.Valid r := by
  obtain ⟨⟨x,p,q,rhs⟩,mem,hr⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .enter mem
  · exact g.validProgram hr

private def meaning : State N F T → List F → List T → Prop
  | .entry x, s, w => g.Derives x s w
  | .work p q rhs, s, w => ∃ t, s = p ++ t ∧ g.Expands (q.reverse ++ t) rhs w

private def phrase (s : List F) : Form (State N F T) T → List T → Prop
  | [], w => w = []
  | .inl x :: rhs, w => ∃ u v, w = u ++ v ∧ g.meaning x s u ∧ phrase s rhs v
  | .inr t :: rhs, w => ∃ v, w = t :: v ∧ phrase s rhs v

private theorem single {s x w} (h : g.phrase s [.inl x] w) : g.meaning x s w := by
  obtain ⟨u,v,rfl,d,rfl⟩ := h
  simpa using d

private theorem lower {s rhs w} (h : g.phrase s (liftForm rhs) w) :
    g.Expands s rhs w := by
  induction rhs generalizing w with
  | nil => obtain rfl := h; exact .nil
  | cons a tail ih =>
    cases a with
    | inl x =>
      obtain ⟨_,_,rfl,d,r⟩ := h
      exact .child d (ih r)
    | inr t =>
      obtain ⟨_,rfl,r⟩ := h
      exact .terminal (ih r)

theorem sound {x : N} {s : List F} {w : List T} (h : g.compile.Derives (.entry x) s w) :
    g.Derives x s w := by
  refine IG.Grammar.Derives.rec
    (motive_1 := fun x s w _ => g.meaning x s w)
    (motive_2 := fun s rhs w _ => g.phrase s rhs w)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s w mem _ ih
    cases g.valid mem with
    | enter hm =>
      obtain ⟨t,rfl,e⟩ := g.single ih
      exact .replace hm (by simpa using e)
    | exit =>
      exact ⟨s,rfl,g.lower ih⟩
  · intro x y f s w mem _ ih
    cases g.valid mem with
    | add =>
      obtain ⟨t,eq,e⟩ := ih
      simp only [List.nil_append] at eq
      subst t
      exact ⟨s,rfl,by simpa using e⟩
  · intro x f rhs s w mem _ ih
    cases g.valid mem with
    | remove =>
      obtain ⟨t,rfl,e⟩ := g.single ih
      exact ⟨t,rfl,e⟩
  · intro; rfl
  · intro _ _ _ _ _ ih; exact ⟨_,rfl,ih⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂; exact ⟨_,_,rfl,ih₁,ih₂⟩

theorem derives_iff (x : N) (s : List F) (w : List T) :
    g.compile.Derives (.entry x) s w ↔ g.Derives x s w :=
  ⟨g.sound,g.complete⟩

theorem compile_iff (w : List T) : g.compile.Generates w ↔ g.Generates w :=
  g.derives_iff _ _ _

end Grammar

/-- Every ordinary Aho production has a one-step interpretation in the DSL. -/
def liftRule : IG.Rule N F T → Rule N F T
  | .copy x rhs => .copy x rhs
  | .push x y f => .push x [f] [.inl y]
  | .pop x f rhs => .pop x [f] rhs

def embed (g : IG.Grammar N F T) : Grammar N F T :=
  ⟨g.start, g.rules.map liftRule⟩

theorem embed_iff (g : IG.Grammar N F T) (x : N) (s : List F) (w : List T) :
    (embed g).Derives x s w ↔ g.Derives x s w := by
  constructor
  · intro d
    refine Grammar.Derives.rec
      (motive_1 := fun a t u _ => g.Derives a t u)
      (motive_2 := fun t ys u _ => g.Expands t ys u)
      ?_ ?_ ?_ ?_ d
    · intro x p q rhs s w mem _ ih
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
      cases r <;> simp only [liftRule,Rule.copy,Rule.push,Rule.pop,Rule.mk.injEq] at eq <;>
        rcases eq with ⟨rfl,rfl,rfl,rfl⟩
      · exact .copy hr ih
      · cases ih with
        | child hc htail =>
          cases htail
          simpa using IG.Grammar.Derives.push hr hc
      · exact .pop hr ih
    · intro; exact .nil
    · intro _ _ _ _ _ ih; exact .terminal ih
    · intro _ _ _ _ _ _ _ d e; exact .child d e
  · intro d
    refine IG.Grammar.Derives.rec
      (motive_1 := fun a t u _ => (embed g).Derives a t u)
      (motive_2 := fun t ys u _ => (embed g).Expands t ys u)
      ?_ ?_ ?_ ?_ ?_ ?_ d
    · intro _ _ t _ mem _ ih
      exact .replace (s := t) (p := []) (q := []) (List.mem_map_of_mem (f := liftRule) mem) ih
    · intro a b f t u mem _ ih
      refine .replace (s := t) (p := []) (q := [f]) (rhs := [.inl b])
        (List.mem_map_of_mem (f := liftRule) mem) ?_
      simpa using Grammar.Expands.child ih .nil
    · intro _ f _ t _ mem _ ih
      exact .replace (s := t) (p := [f]) (q := []) (List.mem_map_of_mem (f := liftRule) mem) ih
    · intro; exact .nil
    · intro _ _ _ _ _ ih; exact .terminal ih
    · intro _ _ _ _ _ _ _ a b; exact .child a b

theorem embed_language (g : IG.Grammar N F T) (w : List T) :
    (embed g).Generates w ↔ g.Generates w := embed_iff g _ _ _

end CM.IG.StackExt
