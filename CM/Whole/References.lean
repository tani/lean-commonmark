import CM.Grammar
import CM.Ext.RefsLook
import CM.Ext.Reference

/-!
# A source-to-definitions pass independent of any reference environment

Every paragraph emits its definition events in order, including shadowed
bindings. The block parser visits all nested lists and quotes using the
same control and sequence actions. No binding lookup or hash table update
is needed to select a block or to find the events. Interpreting its output
with first-wins insertion recovers both components of the original block
parser, even across an early return for a setext heading.
-/
namespace CM.Whole.References
open BlockGrammar ExtRefs

abbrev Binding := Key × Target
abbrev Tape := List Binding

def collect (env : Refs) (w : Tape) : Refs :=
  w.foldl (fun s e => s.insertIfNew e.1.val e.2) env

theorem collect_append (env : Refs) (v w : Tape) :
    collect env (v ++ w) = collect (collect env v) w :=
  List.foldl_append

def scan (xs : Chars) : Tape × Chars := bindings id xs

theorem consume_eq (env : Refs) (xs : Chars) :
    consumeDefs env xs = (collect env (scan xs).1, (scan xs).2) := by
  unfold scan
  induction env, xs using consumeDefs.induct with
  | case1 env xs h =>
    rw [consumeDefs_none env h,bindings]
    split
    · rfl
    · rename_i _ _ _ he; rw [h] at he; contradiction
  | case2 env xs k t rest h ih =>
    rw [consumeDefs_some env h,ih,bindings.eq_1 id xs]
    split
    · rename_i he; rw [h] at he; contradiction
    · rename_i _ _ _ he; rw [h] at he; cases he; rfl

def gather (events : Tape) (s : String) : Tape × String :=
  let (w,tail) := scan s.toList
  (events ++ w,(String.mk tail).trim)

theorem definitions_eq (env : Refs) (w : Tape) (s : String) :
    definitions (collect env w) s = (collect env (gather w s).1,(gather w s).2) := by
  simp only [definitions,consume_eq,gather,collect_append]

private def stepMap {A B : Type} (f : A → B) : ForInStep A → ForInStep B
  | .yield s => .yield (f s)
  | .done s => .done (f s)

private theorem map_range {A B C D : Type} {r : Std.Range} {init : A} {init' : B}
    {step : Nat → A → Id (ForInStep A)} {step' : Nat → B → Id (ForInStep B)}
    {finish : A → Id C} {finish' : B → Id D} (f : A → B) (g : C → D)
    (hi : init' = f init)
    (hs : ∀ i x, step' i (f x) = stepMap f (step i x))
    (hf : ∀ x, finish' (f x) = g (finish x)) :
    Id.run (forIn r init' step' >>= finish') = g (Id.run (forIn r init step >>= finish)) := by
  subst init'
  rw [Std.Range.forIn_eq_forIn_range',Std.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = xs
  induction xs generalizing init with
  | nil =>
    rw [List.forIn_nil,List.forIn_nil]
    exact hf _
  | cons i is ih =>
    simp only [List.forIn_cons,Id.bind_eq,hs]
    cases h : step i init with
    | done s => exact hf _
    | yield s => exact ih (init := s)

def paragraphEvents (src : Source) (path : Path) (atLine : Nat) (first : Line) (w : Tape) :
    Option Block × Nat × Tape := Id.run do
  let mut lines := #[(String.mk first.chars).trimLeft]
  let mut next := atLine + 1
  let mut currentRefs := w
  for i in [atLine + 1:src.size] do
    let v := view path src[i]!
    match opening v true with
    | .setext level =>
      let (events, text) := gather currentRefs (String.intercalate "\n" lines.toList)
      if !text.isEmpty then return (some (.heading level text), i + 1, events)
      currentRefs := events
      lines := #[(String.mk v.line.chars).trimLeft]
      next := i + 1
    | .text =>
      lines := lines.push (String.mk v.line.chars).trimLeft
      next := i + 1
    | _ => break
  let (events,text) := gather currentRefs (String.intercalate "\n" lines.toList)
  return (if text.isEmpty then none else some (.para text), next, events)

private abbrev Result (A : Type) := Option Block × Nat × A
private abbrev Loop (A : Type) := MProd (Option (Result A)) (MProd A (MProd (Array String) Nat))

private def interpretResult (env : Refs) (s : Result Tape) : Result Refs :=
  (s.1,s.2.1,collect env s.2.2)

private def interpretLoop (env : Refs) (s : Loop Tape) : Loop Refs :=
  ⟨s.fst.map (interpretResult env),⟨collect env s.snd.fst,s.snd.snd⟩⟩

theorem paragraph_eq (src : Source) (path : Path) (pos : Nat) (first : Line)
    (env : Refs) (w : Tape) :
    paragraph src path pos first (collect env w) =
      let a := paragraphEvents src path pos first w
      (a.1, a.2.1, collect env a.2.2) := by
  change _ = interpretResult env (paragraphEvents src path pos first w)
  unfold paragraph paragraphEvents
  apply map_range (interpretLoop env) (interpretResult env)
  · rfl
  · intro i a
    simp only [interpretLoop,Id.bind_eq,Id.pure_eq,definitions_eq]
    cases opening (view path src[i]!) true <;> try rfl
    simp only
    split <;> rfl
  · intro a
    simp only [interpretLoop,Id.bind_eq,Id.pure_eq,definitions_eq]
    cases a.fst <;> rfl


structure Progress where
  seq : Sequence
  pos : Nat
  events : Tape

def install (env : Refs) (c : Progress) : Cursor := ⟨c.seq,c.pos,collect env c.events⟩

inductive Action where
  | stop
  | advance (next : Progress)
  | enter (child : Input) (merge : Sequence → Sequence)

def emit (kind : Literal) (src : Source) (path : Path) (l : Line)
    (c : Progress) : Action :=
  let (node,stop) := literal kind src path c.pos l
  .advance ⟨c.seq.add (some node),stop,c.events⟩

/-- Block selection inspects no definition values. Both forms of descent
preserve the exact source order of emitted events, including duplicates. -/
def dispatch (src : Source) (input : Input) (c : Progress) : Action :=
  if c.pos ≥ src.size then .stop
  else
    let v := input.current src c.pos
    if v.missing.isSome then .stop
    else
      match opening v false with
      | .blank =>
        if input.emptyItem && c.pos == input.idx + 1 then .stop
        else
          let s := if c.seq.seen then { c.seq with gap := true } else c.seq
          .advance ⟨s, c.pos + 1, c.events⟩
      | .quote child =>
        .enter ⟨input.path.push .quote,c.pos,some child⟩
          fun s => c.seq.add (some (.quote s.finish.reverse))
      | .item m => .enter ⟨input.path.push (.item m.width),c.pos,some m.body⟩ (c.seq.item m)
      | .thematic => .advance ⟨c.seq.add (some .thematic),c.pos + 1,c.events⟩
      | .heading n s => .advance ⟨c.seq.add (some (.heading n s)),c.pos + 1,c.events⟩
      | .indented => emit .indented src input.path v.line c
      | .fence f => emit (.fence f) src input.path v.line c
      | .html e => emit (.html e) src input.path v.line c
      | .text | .setext _ =>
        let (node,stop,events) := paragraphEvents src input.path c.pos v.line c.events
        .advance ⟨c.seq.add node,stop,events⟩

def lower (env : Refs) : Action → Instruction
  | .stop => .stop
  | .advance n => .advance (install env n)
  | .enter child merge => .push child fun body => ⟨merge body.seq,body.pos,body.refs⟩

theorem dispatch_eq (src : Source) (input : Input) (env : Refs) (c : Progress) :
    instruction src input (install env c) = lower env (dispatch src input c) := by
  simp only [instruction,dispatch,install,paragraph_eq]
  split
  · rfl
  · split
    · rfl
    · cases opening (input.current src c.pos) false <;> try rfl
      simp only
      split <;> rfl

def siblings (src : Source) (i : Input) (body : Input → Progress → Progress) :
    Nat → Progress → Progress
  | 0, c => c
  | n+1, c =>
    match dispatch src i c with
    | .stop => c
    | .advance t => siblings src i body n t
    | .enter j merge =>
      let x := body j ⟨{},j.idx,c.events⟩
      siblings src i body n ⟨merge x.seq,x.pos,x.events⟩

def walk (src : Source) (i : Input) : Nat → Nat → Progress → Progress
  | 0, _, c => c
  | d+1, n, c => siblings src i (fun j => walk src j d (src.size - j.idx)) n c

theorem walk_eq (src : Source) (env : Refs) (i : Input) (d n : Nat) (c : Progress) :
    run src i d n (install env c) = install env (walk src i d n c) := by
  induction d generalizing i n c with
  | zero => rfl
  | succ d sub =>
    simp only [run,walk]
    induction n generalizing c with
    | zero => rfl
    | succ n rest =>
      rw [drive,siblings,dispatch_eq]
      cases e : dispatch src i c with
      | stop => rfl
      | advance t => exact rest t
      | enter j merge =>
        let a : Progress := ⟨{},j.idx,c.events⟩
        let y := walk src j d (src.size - j.idx) a
        have body := sub j (src.size - j.idx) a
        change run src j d _ (j.beginAt (install env c).refs) = install env y at body
        simp only [lower,body]
        exact rest ⟨merge y.seq,y.pos,y.events⟩

def extract (s : String) : List Block × Tape :=
  let src := splitSource s
  let out := walk src ⟨#[],0,none⟩ (s.length+1) src.size ⟨{},0,[]⟩
  (out.seq.finish.reverse,out.events)

theorem blocks_eq (s : String) :
    blocks s = ((extract s).1,collect {} (extract s).2) := by
  let src := splitSource s
  let i : Input := ⟨#[],0,none⟩
  have h := walk_eq src {} i (s.length+1) src.size ⟨{},0,[]⟩
  exact congrArg (fun t => (t.seq.finish.reverse,t.refs)) h

theorem blocks_iff (s : String) (bs : List Block) (env : Refs) :
    Blocks s bs env ↔ (extract s).1 = bs ∧ collect {} (extract s).2 = env := by
  rw [BlockGrammar.blocks_iff,blocks_eq,Prod.mk.injEq]

end CM.Whole.References
