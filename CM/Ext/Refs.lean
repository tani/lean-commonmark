import CM.Ext.Class
import CM.BlockProof
import CM.Destination
import CM.Inline

/-!
# Finite observations of CommonMark reference definitions

The source spelling of a successful label has at most 999 Unicode scalars.
Normalization may expand that spelling. Take the *image* of the bounded
source domain, without assuming any length bound on normalized keys.

An observer of a target can report presence alone (the unit type), or
any finite abstraction. The implementation continues to use its hash map.
The proof enumerations have no role in the executable parser.
-/
namespace CM.ExtRefs

/-- All spellings of at most n Unicode scalars. -/
noncomputable def spellings : Nat → List Chars
  | 0 => [[]]
  | n+1 => [] :: IG.Classes.chars.flatMap (fun c => (spellings n).map (c :: ·))

theorem spellings_iff (xs : Chars) (n : Nat) : xs ∈ spellings n ↔ xs.length ≤ n := by
  induction n generalizing xs with
  | zero => simp [spellings]
  | succ n ih =>
    cases xs with
    | nil => simp [spellings]
    | cons c xs =>
      simp only [spellings,List.mem_cons,List.mem_flatMap,List.mem_map,List.cons.injEq]
      constructor
      · rintro (h|⟨_,_,u,hu,_,rfl⟩)
        · contradiction
        · exact Nat.succ_le_succ ((ih u).mp hu)
      · intro h
        exact .inr ⟨c,IG.Classes.mem_chars c,xs,(ih _).mpr (Nat.le_of_succ_le_succ h),rfl,rfl⟩

/-- This overapproximation also contains spellings disallowed by the
lexical grammar. Every lookup that can actually occur is represented. -/
def Normalized (k : String) : Prop :=
  ∃ w : Chars, w.length ≤ 999 ∧ k = normalizeLabel (String.mk w)

abbrev Key := {k : String // Normalized k}

noncomputable def keys : List Key :=
  (spellings 999).pmap
    (fun w (h : w.length ≤ 999) => (⟨normalizeLabel (String.mk w),w,h,rfl⟩ : Key))
    (fun _ h => (spellings_iff _ _).mp h)

theorem mem_keys (k : Key) : k ∈ keys := by
  obtain ⟨k,w,h,rfl⟩ := k
  exact List.mem_pmap.mpr ⟨w,(spellings_iff _ _).mpr h,rfl⟩

theorem label_key {xs rest : Chars} {k : String} (h : label xs = some (k,rest)) :
    Normalized k := by
  obtain ⟨w,_,hw,_,eq,_⟩ := label_iff.mp h
  exact ⟨w,hw,eq⟩

theorem definition_key {xs rest : Chars} {k : String} {t : Target}
    (h : refDef xs = some (k,t,rest)) : Normalized k := by
  simp only [refDef, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,hl,h⟩ := h
  split at h
  · rename_i key cs heq
    cases heq
    simp only [Option.bind_eq_some, Prod.exists, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_⟩ := h
    exact label_key hl
  · contradiction

variable {X Y A : Type}

/-- An explicit finite function space. Repetition in either list poses
no problem, including repeated keys introduced by case folding. -/
def functions [DecidableEq X] (ys : List Y) (fallback : Y) : List X → List (X → Y)
  | [] => [fun _ => fallback]
  | x :: xs => (functions ys fallback xs).flatMap fun f =>
      ys.map fun y z => if z = x then y else f z

private theorem functions_on [DecidableEq X] (ys : List Y) (all : ∀ y, y ∈ ys)
    (fallback : Y) (xs : List X) (f : X → Y) :
    ∃ g ∈ functions ys fallback xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,ok⟩ := ih
    refine ⟨_, List.mem_flatMap.mpr ⟨_,hg,List.mem_map.mpr ⟨f x,all _,rfl⟩⟩,?_⟩
    intro z hz
    by_cases e : z = x
    · subst z; simp
    · simpa [e] using ok z ((List.mem_cons.mp hz).resolve_left e)

theorem functions_all [DecidableEq X] (ys : List Y) (all : ∀ y, y ∈ ys)
    (fallback : Y) (xs : List X) (every : ∀ x, x ∈ xs) (f : X → Y) :
    f ∈ functions ys fallback xs := by
  obtain ⟨g,hg,e⟩ := functions_on ys all fallback xs f
  exact (show g = f from funext fun x => e x (every x)) ▸ hg

abbrev Store (A : Type) := Key → Option A

noncomputable def stores (values : List A) : List (Store A) :=
  functions (none :: values.map some) none keys

theorem mem_stores (values : List A) (all : ∀ a, a ∈ values) (s : Store A) :
    s ∈ stores values := by
  refine functions_all _ ?_ _ _ mem_keys _
  intro v
  cases v with
  | none => exact List.mem_cons_self
  | some a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all a))

def project (obs : Target → A) (refs : Refs) : Store A :=
  fun k => refs[k.val]?.map obs

def insert (s : Store A) (k : Key) (a : A) : Store A :=
  fun j => if j = k then (s k).or (some a) else s j

theorem project_insert (obs : Target → A) (refs : Refs) (k : Key) (v : Target) :
    project obs (refs.insertIfNew k.val v) = insert (project obs refs) k (obs v) := by
  funext j
  unfold project insert
  rw [Std.HashMap.getElem?_insertIfNew]
  by_cases he : j = k
  · subst j
    by_cases h : k.val ∈ refs
    · simp [h, Std.HashMap.getElem?_eq_some_getElem (h' := h)]
    · simp [h, Std.HashMap.getElem?_eq_none h]
  · have ne : k.val ≠ j.val := fun h => he (Subtype.ext h.symm)
    simp [ne,he]

/-- Keep only binding events and the suffix after the maximal prefix of definitions. -/
def bindings (obs : Target → A) (xs : Chars) : List (Key × A) × Chars :=
  match h : refDef xs with
  | none => ([],xs)
  | some (k,v,rest) =>
    let b := bindings obs rest
    ((⟨k,definition_key h⟩,obs v) :: b.1,b.2)
termination_by xs.length
decreasing_by exact (refDef_progress h).2

open BlockGrammar

theorem project_consumeDefs (obs : Target → A) (refs : Refs) (xs : Chars) :
    (project obs (consumeDefs refs xs).1,(consumeDefs refs xs).2) =
    ((bindings obs xs).1.foldl (fun s kv => insert s kv.1 kv.2) (project obs refs),
      (bindings obs xs).2) := by
  induction refs, xs using consumeDefs.induct with
  | case1 refs xs h =>
    rw [consumeDefs_none refs h,bindings]
    split
    · rfl
    · rename_i _ _ _ he; rw [h] at he; contradiction
  | case2 refs xs k v tail h ih =>
    rw [consumeDefs_some refs h,ih,bindings.eq_1 obs xs]
    split
    · rename_i he; rw [h] at he; contradiction
    · rename_i k' v' tail' he
      rw [h] at he
      cases he
      rw [project_insert obs refs (⟨k,definition_key h⟩ : Key) v]
      rfl

def readLabel (xs : Chars) : Option (Key × Chars) :=
  match e : label xs with
  | none => none
  | some (k,tail) => some (⟨k,label_key e⟩,tail)

theorem readLabel_none {xs : Chars} (h : label xs = none) : readLabel xs = none := by
  unfold readLabel
  split
  · rfl
  · rename_i _ _ e; rw [h] at e; contradiction

theorem readLabel_some {xs ys : Chars} {k : String} (h : label xs = some (k,ys)) :
    readLabel xs = some (⟨k,label_key h⟩,ys) := by
  unfold readLabel
  split
  · rename_i e; rw [h] at e; contradiction
  · rename_i _ _ e; rw [h] at e; cases e; rfl

/-- Reference decisions use the finite part of the environment, retaining
the original suffix verbatim. All three reference forms are covered. -/
def reference (s : Store A) (raw after : Chars) : Option (A × Chars) := do
  match readLabel after with
  | some (k,tail) => return (← s k, tail)
  | none =>
    match readLabel raw with
    | none => none
    | some (k,tail) =>
      guard (tail == after)
      let value ← s k
      match after with
      | '[' :: ']' :: rest => return (value,rest)
      | _ => return (value,after)

theorem project_reference (obs : Target → A) (refs : Refs) (raw after : Chars) :
    (InlineGrammar.reference ⟨refs,raw,after⟩).map (fun x => (obs x.1,x.2)) =
      reference (project obs refs) raw after := by
  unfold reference InlineGrammar.reference
  cases h : label after with
  | some p =>
    obtain ⟨k,tail⟩ := p
    simp [h,readLabel_some h,project]
    cases refs[k]? <;> rfl
  | none =>
    cases e : label raw with
    | none => simp [h,e,readLabel_none h,readLabel_none e]
    | some p =>
      obtain ⟨k,tail⟩ := p
      simp [h,e,readLabel_none h,readLabel_some e,project]
      by_cases t : tail = after
      · simp [t,guard]
        cases refs[k]? <;> simp
        split
        · rfl
        · rename_i _ reject
          split
          · exact False.elim (reject _ rfl)
          · rfl
      · simp [t,guard]; rfl

/-- Exact observed result of collecting a prefix of reference definitions
and then resolving a bracket, including the unconsumed input of both
phases. No target-length bound or agreement of environments is assumed. -/
theorem definition_reference (obs : Target → A) (refs : Refs) (xs raw after : Chars) :
    ((consumeDefs refs xs).2,
      (InlineGrammar.reference ⟨(consumeDefs refs xs).1,raw,after⟩).map
        (fun x => (obs x.1,x.2))) =
    ((bindings obs xs).2, reference ((bindings obs xs).1.foldl
      (fun s kv => insert s kv.1 kv.2) (project obs refs)) raw after) := by
  obtain ⟨env,rest⟩ := Prod.mk.inj (project_consumeDefs obs refs xs)
  rw [project_reference,env,rest]

end CM.ExtRefs
