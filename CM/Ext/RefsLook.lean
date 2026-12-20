import CM.Ext.Refs
import CM.Ext.Look

/-!
# First-definition semantics, including forward references

The alphabet contains *events*. A definition records a normalized key
and a finite observation of a target. A query specifies the expected
observation of the first definition anywhere in the stream, including an
explicit absence claim. Arbitrary other symbols are permitted. The compiler
is parametric in the surrounding IG. It does not guess a tokenization of
the original Markdown or emit the unbounded URL and title strings.
-/
namespace CM.ExtRefs

variable {A T N F : Type}

inductive Event (A : Type) where
  | define (key : Key) (value : A)
  | query (key : Key) (expected : Option A)
  | plain

def Event.update (s : Store A) : Event A → Store A
  | .define k v => insert s k v
  | _ => s

def Event.holds (s : Store A) : Event A → Prop
  | .query k o => s k = o
  | _ => True

/-- The state records the first observed binding per key in a suffix,
and a test describing all the query obligations in that suffix. -/
abbrev State (A : Type) := Store A × (Store A → Bool)

structure Policy (A T : Type) where
  values : List A
  all : ∀ a, a ∈ values
  event : T → Event A
  initial : Store A

namespace Policy
variable (p : Policy A T)

/-- Left-to-right semantics with arbitrary forward or backward references. -/
def Valid (w : List T) : Prop :=
  let final := w.foldl (fun s t => Event.update s (p.event t)) p.initial
  ∀ t ∈ w, Event.holds final (p.event t)

variable [DecidableEq A]

def accept (q : State A) : Bool :=
  q.2 (fun k => (p.initial k).or (q.1 k))

def advance (t : T) (q : State A) : State A :=
  match p.event t with
  | .define k v => (fun j => if j = k then some v else q.1 j, q.2)
  | .query k o => (q.1, fun s => decide (s k = o) && q.2 s)
  | .plain => q

noncomputable def machine : IG.Look.DFA (State A) T := by
  classical
  let tests := functions [true,false] false (stores p.values)
  refine ⟨(stores p.values).flatMap (fun s => tests.map (s,·)), ?_,
    p.advance, (fun _ => none, fun _ => true)⟩
  rintro ⟨s,f⟩
  refine List.mem_flatMap.mpr ⟨s,mem_stores _ p.all s,List.mem_map.mpr ⟨f,?_,rfl⟩⟩
  apply functions_all _ _ _ _ (mem_stores _ p.all)
  intro b
  cases b <;> simp

theorem bindings_run (w : List T) (s : Store A) :
    w.foldl (fun u t => Event.update u (p.event t)) s =
      fun k => (s k).or ((p.machine.run w).1 k) := by
  induction w generalizing s with
  | nil =>
    funext k
    change s k = (s k).or none
    cases s k <;> rfl
  | cons t w ih =>
    rw [List.foldl_cons,ih,IG.Look.DFA.run_cons]
    change _ = fun k => (s k).or ((p.advance t (p.machine.run w)).1 k)
    unfold advance
    cases e : p.event t with
    | plain | query => rfl
    | define k v =>
      funext j
      by_cases hj : j = k
      · subst j; simp [Event.update,insert,Option.or_assoc]
      · simp [Event.update,insert,hj]

theorem queries_run (w : List T) (s : Store A) :
    (p.machine.run w).2 s = true ↔ ∀ t ∈ w, Event.holds s (p.event t) := by
  induction w with
  | nil => exact iff_of_true rfl (by simp)
  | cons t w ih =>
    rw [IG.Look.DFA.run_cons,List.forall_mem_cons]
    change (p.advance t (p.machine.run w)).2 s = true ↔ _
    unfold advance
    cases e : p.event t <;> simp [Event.holds,ih]

theorem valid_iff (w : List T) : p.accept (p.machine.run w) = true ↔ p.Valid w := by
  unfold Valid accept
  rw [p.bindings_run,p.queries_run]

/-- Execute the filter by folding over the actual input. Neither the
candidate keys nor the finite function spaces are enumerated. -/
def check (w : List T) : Bool :=
  p.accept (w.foldr p.advance (fun _ => none, fun _ => true))

theorem check_iff (w : List T) : p.check w = true ↔ p.Valid w :=
  p.valid_iff w

noncomputable def compile (g : IG.Grammar N F T) :
    IG.Grammar (IG.Look.Tag N (State A)) F T :=
  IG.Look.intersect g p.machine p.accept

theorem compile_iff (g : IG.Grammar N F T) (w : List T) :
    (p.compile g).Generates w ↔ g.Generates w ∧ p.Valid w := by
  rw [compile,IG.Look.intersect_iff,p.valid_iff]

end Policy

/-- A concrete annotated reference stream can carry unbounded targets.
Only their finite observations reach the control state. -/
inductive Raw (A : Type) where
  | define (key : Key) (target : Target)
  | query (key : Key) (expected : Option A)
  | plain

namespace Raw

def observe (obs : Target → A) : Raw A → Event A
  | .define k v => .define k (obs v)
  | .query k o => .query k o
  | .plain => .plain

def collect (refs : Refs) : Raw A → Refs
  | .define k v => refs.insertIfNew k.val v
  | _ => refs

def agrees (obs : Target → A) (refs : Refs) : Raw A → Prop
  | .query k o => refs[k.val]?.map obs = o
  | _ => True

theorem collect_project (obs : Target → A) (env : Refs) (w : List (Raw A)) :
    w.foldl (fun s t => Event.update s (observe obs t)) (project obs env) =
      project obs (w.foldl collect env) := by
  induction w generalizing env with
  | nil => rfl
  | cons t w ih =>
    rw [List.foldl_cons,List.foldl_cons]
    cases t with
    | plain | query => exact ih env
    | define k v =>
      simp only [observe,Event.update,collect,← project_insert]
      exact ih _

def policy (values : List A) (all : ∀ a, a ∈ values) (obs : Target → A) (env : Refs) :
    Policy A (Raw A) := ⟨values,all,observe obs,project obs env⟩

theorem exact_filter [DecidableEq A] (values : List A) (all : ∀ a, a ∈ values)
    (obs : Target → A) (env : Refs) (g : IG.Grammar N F (Raw A)) (w : List (Raw A)) :
    ((policy values all obs env).compile g).Generates w ↔
    g.Generates w ∧ ∀ e ∈ w, agrees obs (w.foldl collect env) e := by
  rw [Policy.compile_iff]
  simp only [Policy.Valid,policy,collect_project]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  cases t <;> rfl

end Raw

end CM.ExtRefs
