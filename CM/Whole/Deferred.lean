import CM.Whole.References
import CM.SpanIG

/-!
# Choosing references using finite presence control

The first pass extracts all definition events. In the second pass a
candidate *presence* table suffices to choose syntax, including reference
failures, image nesting, direct link priority and invalidated openers.
The payload stack is replaced by a list of deferred actions. Concrete URL
and title strings are looked up only when these actions are interpreted.
-/
namespace CM.Whole.Deferred
open ExtRefs InlineGrammar SpanIG

abbrev Presence := Store Unit

/-- The authoritative key for this lookup, even if no binding exists. -/
def request (raw after : Chars) : Option (Key × Chars) :=
  ExtRefs.reference (fun k => some k) raw after

theorem request_eq {A : Type} (s : Store A) (raw after : Chars) :
    ExtRefs.reference s raw after =
      (request raw after).bind (fun q => (s q.1).map (·,q.2)) := by
  unfold request ExtRefs.reference
  cases e : readLabel after with
  | some p =>
    obtain ⟨k,z⟩ := p
    simp; cases s k <;> rfl
  | none =>
    cases h : readLabel raw with
    | none => rfl
    | some p =>
      obtain ⟨k,z⟩ := p
      by_cases eq : z = after
      · subst z
        cases hs : s k <;> simp [hs,guard]
        all_goals split <;> simp [hs]
      · simp [eq,guard]; rfl

/-- Direct links supply literal targets. Indirect links supply only keys. -/
inductive Gift where
  | literal (t : Target)
  | key (k : Key)

def Gift.value (r : Store Target) : Gift → Target
  | .literal t => t
  | .key k => (r k).getD default

abbrev Candidate := Option (Gift × Chars × Char)

def candidate (raw after : Chars) : Candidate :=
  match inlineTarget after with
  | some (t,z) => some (.literal t,z,')')
  | none => (request raw after).map fun (k,z) => (.key k,z,']')

def ask : Candidate → Option Key
  | some (.key k,_,_) => some k
  | _ => none

def choose (m : Presence) : Candidate → Candidate
  | some (.key k,z,c) => (m k).map (fun _ => (.key k,z,c))
  | other => other

def instantiate (r : Store Target) (a : Gift × Chars × Char) :=
  (a.1.value r,a.2)

def present (env : Refs) : Presence := project (fun _ => ()) env

theorem link_eq (env : Refs) (raw after : Chars) :
    derive linkRules ⟨env,raw,after⟩ =
    (choose (present env) (candidate raw after)).map (instantiate (project id env)) := by
  have exactRef : InlineGrammar.reference ⟨env,raw,after⟩ =
      (request raw after).bind (fun q => (project id env q.1).map (·,q.2)) := by
    rw [← request_eq,← project_reference]
    cases InlineGrammar.reference ⟨env,raw,after⟩ <;> rfl
  cases d : inlineTarget after with
  | some p =>
    obtain ⟨t,z⟩ := p
    simp [candidate,derive,linkRules,rule,d,choose,instantiate,Gift.value]
  | none =>
    simp only [candidate,derive,linkRules,rule,d,exactRef,List.findSome?_cons]
    cases e : request raw after with
    | none => rfl
    | some p =>
      obtain ⟨k,z⟩ := p
      simp only [choose,present,instantiate,project,Gift.value,Option.map_some,Option.bind_some]
      cases hh : env[k.val]? <;> simp [instantiate,Gift.value,project,hh]

inductive Action where
  | push (xs : Stack)
  | wrap (image : Bool) (gift : Gift) (count : Nat)

/-- Newest command first. Bracketed targets never influence delimiter
reductions or the number of consumed characters. -/
def execute (r : Store Target) : List Action → Stack
  | [] => []
  | .push xs :: commands => xs ++ execute r commands
  | .wrap img g count :: commands =>
    let items := execute r commands
    let body := resolve (items.take (count-1))
    let v := if img then Inline.image (g.value r) body else Inline.link (g.value r) body
    .node v :: items.drop count

structure Plan where
  rest : Chars
  prev : Char := '\n'
  height : Nat := 0
  brackets : List Bracket := []
  epoch : Nat := 0
  commands : List Action := []

def Plan.head (s : Plan) : State := ⟨{},s.rest,s.prev,[],s.height,s.brackets,s.epoch⟩

def materialize (env : Refs) (s : Plan) : State :=
  { s.head with refs := env, items := execute (project id env) s.commands }

def Plan.push (s : Plan) (t : State) : Plan :=
  ⟨t.rest,t.prev,t.height,t.brackets,t.epoch,.push t.items :: s.commands⟩

private def attach (env : Refs) (items : Stack) (s : State) : State :=
  { s with refs := env, items := s.items ++ items }

private theorem plain (env : Refs) (items : Stack) (s : State) (k : Kind) (h : k ≠ .close) :
    perform k (attach env items s) = (perform k s).map (attach env items) := by
  cases k with
  | close => contradiction
  | escape =>
    simp only [perform,escapeRule,attach]
    split
    · split
      · rfl
      · simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]; rfl
    · rfl
  | entity =>
    simp only [perform,entityRule,attach]
    split
    · simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
      rfl
    · rfl
  | code =>
    simp only [perform,codeRule,attach]
    split
    · split <;> rfl
    · rfl
  | auto =>
    simp only [perform,autoRule,attach]
    split
    · simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
      rfl
    · rfl
  | html =>
    simp only [perform,htmlRule,attach]
    split
    · simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
      rfl
    · rfl
  | delim =>
    simp only [perform,delimiterRule,attach]
    split
    · simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
      rfl
    · rfl
  | image | link =>
    simp only [perform,openBracket,attach]
    split
    · simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
      rfl
    · rfl
  | br =>
    simp only [perform,breakRule,attach]
    split <;> rfl
  | text =>
    simp only [perform,textRule,attach]
    split <;> rfl


/-- Every actual question, including a failed lookup. Inactive brackets and
successful direct links issue no reference lookup. -/
def Plan.ticket (s : Plan) : Candidate :=
  match s.rest, s.brackets with
  | ']' :: after, b :: _ =>
    if !b.image && b.epoch != s.epoch then none else candidate b.raw after
  | _, _ => none

def close (m : Presence) (s : Plan) : Option Plan := do
  let ']' :: after := s.rest | none
  let b :: older := s.brackets | none
  let literal : Plan :=
    ⟨after,']',s.height+1,older,s.epoch,.push [.node (.text "]")] :: s.commands⟩
  let some (g,z,c) := choose m s.ticket | return literal
  return ⟨z,c,b.index+1,older,(if b.image then s.epoch else s.epoch+1),
    .wrap b.image g (s.height - b.index) :: s.commands⟩

theorem close_exact (env : Refs) (s : Plan) :
    closeBracket (materialize env s) =
    (close (present env) s).map (materialize env) := by
  simp only [closeBracket,close,materialize,Plan.head,Plan.ticket]
  cases e : s.rest with
  | nil => rfl
  | cons c cs =>
    by_cases hc : c = ']'
    · subst c
      cases b : s.brackets with
      | nil => rfl
      | cons h t =>
        simp only [link_eq]
        split
        · rfl
        · cases choose (present env) (candidate h.raw cs) <;> rfl
    · simp [hc]

def attempt (m : Presence) (s : Plan) (k : Kind) : Option Plan :=
  if k = .close then close m s else (perform k s.head).map s.push

def step (m : Presence) (s : Plan) : Option Plan :=
  priority.findSome? (attempt m s)

theorem attempt_exact (env : Refs) (s : Plan) (k : Kind) :
    perform k (materialize env s) =
    (attempt (present env) s k).map (materialize env) := by
  rw [attempt]
  split
  · subst k; exact close_exact env s
  · rename_i h
    rw [Option.map_map]
    exact plain env (execute (project id env) s.commands) s.head k h

theorem step_exact (env : Refs) (s : Plan) :
    derive productions (materialize env s) = (step (present env) s).map (materialize env) := by
  rw [step,List.map_findSome?]
  have h : (Option.map (materialize env) ∘ attempt (present env) s)
      = fun k => perform k (materialize env s) := by
    funext k; exact (attempt_exact env s k).symm
  rw [h]; rfl

def run (m : Presence) : Nat → Plan → Plan × List Key
  | 0, s => (s,[])
  | n+1, s =>
    match step m s with
    | none => (s,(ask s.ticket).toList)
    | some t =>
      let out := run m n t
      (out.1,(ask s.ticket).toList ++ out.2)

theorem run_exact (env : Refs) (n : Nat) (s : Plan) :
    InlineGrammar.scan n (materialize env s) =
      materialize env (run (present env) n s).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [InlineGrammar.scan,step_exact,run]
    cases step (present env) s with
    | none => rfl
    | some t => exact ih t


def Agree (m n : Presence) (keys : List Key) : Prop := ∀ k ∈ keys, m k = n k

private theorem choose_congr {m n : Presence} (c : Candidate) (h : Agree m n (ask c).toList) :
    choose m c = choose n c := by
  cases c with
  | none => rfl
  | some x =>
    obtain ⟨g,z,c⟩ := x
    cases g with
    | literal => rfl
    | key k =>
      have e := h k (by simp [ask])
      simp only [choose,e]

theorem step_congr {m n : Presence} (s : Plan) (h : Agree m n (ask s.ticket).toList) :
    step m s = step n s := by
  have eq : close m s = close n s := by
    unfold close
    rw [choose_congr s.ticket h]
  have eq₂ : attempt m s = attempt n s := by funext k; simp only [attempt,eq]
  rw [step,step,eq₂]

theorem run_congr {m n : Presence} (fuel : Nat) (s : Plan)
    (h : Agree m n (run m fuel s).2) : run m fuel s = run n fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ f ih =>
    rw [run] at h ⊢
    rw [run.eq_2 n]
    cases e : step m s <;> rw [e] at h
    · rw [← step_congr s (show Agree m n _ from h),e]
    · rename_i t
      have h₁ : Agree m n (ask s.ticket).toList :=
        fun k hk => h k (List.mem_append_left _ hk)
      have h₂ : Agree m n (run m f t).2 :=
        fun k hk => h k (List.mem_append_right _ hk)
      rw [← step_congr s h₁,e]
      simp only [ih t h₂]

def plan (m : Presence) (s : String) : Plan × List Key :=
  run m s.length {rest := s.toList}

def render (m : Presence) (r : Store Target) (s : String) : List Inline :=
  resolve (execute r (plan m s).1.commands)

theorem render_eq (m : Presence) (env : Refs) (s : String)
    (h : Agree m (present env) (plan m s).2) :
    render m (project id env) s = inlines env s := by
  have eq : plan m s = plan (present env) s := run_congr _ _ h
  rw [render,eq]
  exact (congrArg (fun t : State => resolve t.items)
    (run_exact env s.length {rest := s.toList})).symm

/-- Every inline string visited by the actual forest resolution. -/
def leaves : Block → List String
  | .para s | .heading _ s => [s]
  | .quote bs => bs.flatMap leaves
  | .list _ _ items => items.flatMap (fun bs => bs.flatMap leaves)
  | _ => []
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rename_i h₁ x h₂; have := List.sizeOf_lt_of_mem h₁; have := List.sizeOf_lt_of_mem h₂; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

theorem resolveBlock_congr {f g : String → List Inline} (b : Block)
    (h : ∀ s ∈ leaves b, f s = g s) : resolveBlock f b = resolveBlock g b := by
  induction b using resolveBlock.induct with
  | case1 s | case2 _ s => rw [resolveBlock,resolveBlock,h s (by simp [leaves])]
  | case3 | case4 | case5 => rw [resolveBlock,resolveBlock]
  | case6 bs ih =>
    rw [resolveBlock,resolveBlock]
    congr 1
    exact List.map_congr_left (fun x hx => ih x hx (fun s hs =>
      h s (by rw [leaves]; exact List.mem_flatMap.mpr ⟨x,hx,hs⟩)))
  | case7 n t items ih =>
    rw [resolveBlock,resolveBlock]
    congr 1
    exact List.map_congr_left fun bs hb => List.map_congr_left fun x hx =>
      ih bs hb x hx (fun s hs => h s (by
        rw [leaves]
        exact List.mem_flatMap.mpr ⟨bs,hb,List.mem_flatMap.mpr ⟨x,hx,hs⟩⟩))

def queries (m : Presence) (bs : List Block) :=
  (bs.flatMap leaves).flatMap fun s => (plan m s).2

theorem elaboration (m : Presence) (env : Refs) (bs : List Block)
    (h : Agree m (present env) (queries m bs)) :
    bs.map (resolveBlock (render m (project id env))) =
    bs.map (resolveBlock (inlines env)) := by
  apply List.map_congr_left
  intro b hb
  apply resolveBlock_congr
  intro s hs
  apply render_eq
  intro k hk
  exact h k (List.mem_flatMap.mpr ⟨s,List.mem_flatMap.mpr ⟨b,hb,hs⟩,hk⟩)


/-! The recognition alphabet carries neither raw URLs nor arbitrary strings.
A key is the image of at most 999 source characters under normalization.
All questions are placed before all definitions, exercising the forward
reference semantics uniformly. -/

abbrev Token := ExtRefs.Event Unit

def policy : Policy Unit Token :=
  ⟨[()],by simp,id,fun _ => none⟩

def claims (m : Presence) (ks : List Key) : List Token :=
  ks.map fun k => .query k (m k)

def facts (w : References.Tape) : List Token :=
  w.map fun t => .define t.1 ()

def tape (m : Presence) (bs : List Block) (w : References.Tape) :=
  claims m (queries m bs) ++ facts w

private theorem fold_claims (m : Presence) (ks : List Key) :
    (claims m ks).foldl ExtRefs.Event.update policy.initial = policy.initial := by
  induction ks with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem fold_facts (env : Refs) (w : References.Tape) :
    (facts w).foldl ExtRefs.Event.update (present env) =
    present (References.collect env w) := by
  induction w generalizing env with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨k,v⟩ := t
    change (facts w).foldl ExtRefs.Event.update (insert (present env) k ()) =
      present (References.collect (env.insertIfNew k.val v) w)
    rw [← ih]
    exact congrArg (List.foldl ExtRefs.Event.update · (facts w))
      (project_insert (fun _ => ()) env k v).symm

theorem valid_iff (m : Presence) (bs : List Block) (w : References.Tape) :
    policy.Valid (tape m bs w) ↔
    Agree m (present (References.collect {} w)) (queries m bs) := by
  have empty : policy.initial = present {} := by
    funext k
    simp [policy,present,project]
  change (∀ t ∈ claims m (queries m bs) ++ facts w, ExtRefs.Event.holds
    ((claims m (queries m bs) ++ facts w).foldl ExtRefs.Event.update policy.initial) t) ↔ _
  rw [List.foldl_append,fold_claims,empty,fold_facts]
  constructor
  · intro h k hk
    exact (show present (References.collect {} w) k = m k from
      h (.query k (m k)) (List.mem_append_left _ (List.mem_map_of_mem hk))).symm
  · intro h t ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      exact (h k hk).symm
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      trivial

private noncomputable def alphabet : List Token :=
  .plain :: keys.flatMap fun k => [.query k none,.query k (some ()),.define k ()]

private theorem mem_alphabet (t : Token) : t ∈ alphabet := by
  cases t with
  | plain => exact List.mem_cons_self
  | query k val =>
    apply List.mem_cons_of_mem
    refine List.mem_flatMap.mpr ⟨k,mem_keys k,?_⟩
    cases val <;> simp
  | define k v =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨k,mem_keys k,by simp⟩

private noncomputable def words : IG.Grammar Unit Unit Token :=
  ⟨(),.copy () [] :: alphabet.map fun t => .copy () [.inr t,.inl ()]⟩

private theorem generates (w : List Token) : words.Generates w := by
  induction w with
  | nil => exact .copy List.mem_cons_self .nil
  | cons t w ih =>
    have r : IG.Rule.copy () [.inr t,.inl ()] ∈ words.rules :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_alphabet t))
    exact .copy r (.terminal (by simpa only [List.append_nil] using
      (IG.Grammar.Expands.child (g := words) (rhs := []) ih .nil)))

noncomputable def grammar := policy.compile words

theorem grammar_iff (w : List Token) : grammar.Generates w ↔ policy.Valid w := by
  rw [grammar,Policy.compile_iff,and_iff_right (generates w)]

/-- Finite choice of presence table, then syntax-directed events. -/
def events (m : Presence) (s : String) :=
  let (bs,w) := References.extract (normalize s)
  tape m bs w

/-- All payload copying takes place in the interpretation of the resulting
command lists. It is not an operation of the reference-checking IG. -/
def finish (m : Presence) (s : String) : Document :=
  let (bs,w) := References.extract (normalize s)
  bs.map (resolveBlock (render m (project id (References.collect {} w))))

theorem finish_eq (m : Presence) (s : String) (h : grammar.Generates (events m s)) :
    finish m s = CM.parse s := by
  rw [grammar_iff] at h
  unfold events at h
  unfold finish CM.parse
  rw [References.blocks_eq]
  cases e : References.extract (normalize s) with
  | mk bs w =>
    rw [e] at h
    exact elaboration m _ bs ((valid_iff m bs w).mp h)

theorem parses_iff (s : String) (d : Document) :
    Parses s d ↔ ∃ m ∈ stores [()], grammar.Generates (events m s) ∧ finish m s = d := by
  rw [CM.parses_iff]
  constructor
  · rintro rfl
    let w := (References.extract (normalize s)).2
    let m := present (References.collect {} w)
    have ok : grammar.Generates (events m s) := by
      rw [grammar_iff]
      change policy.Valid (tape m (References.extract (normalize s)).1 w)
      exact (valid_iff _ _ _).mpr (fun _ _ => rfl)
    exact ⟨m,mem_stores [()] (by simp) m,ok,finish_eq m s ok⟩
  · rintro ⟨m,_,h,rfl⟩
    exact (finish_eq m s h).symm


/-- A concrete finite control witness obtained from definition keys alone.
The closure implementation avoids enumerating the Unicode key space. -/
def witness (s : String) : Presence :=
  (facts (References.extract (normalize s)).2).foldl ExtRefs.Event.update policy.initial

theorem witness_ok (s : String) : grammar.Generates (events (witness s) s) := by
  rw [grammar_iff]
  unfold events witness
  have empty : policy.initial = present {} := by
    funext k; simp [policy,present,project]
  rw [empty,fold_facts]
  cases e : References.extract (normalize s) with
  | mk bs w => exact (valid_iff _ _ _).mpr (fun _ _ => rfl)

theorem check_iff (m : Presence) (s : String) :
    policy.check (events m s) = true ↔ grammar.Generates (events m s) := by
  rw [Policy.check_iff,grammar_iff]

theorem parse_eq (s : String) : finish (witness s) s = CM.parse s :=
  finish_eq _ s (witness_ok s)

end CM.Whole.Deferred
