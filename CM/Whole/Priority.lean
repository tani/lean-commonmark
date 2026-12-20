import CM.Whole.Trial

/-!
# An ordinary IG for first-match checking over inline trial reports

A copy of the original unresolved-bracket count suffices to evaluate
priority on a complete path, including arbitrarily nested brackets and
unsuccessful attempts at links. Path construction is deliberately
independent of the ordering test. Each step supplies its actual trials.
-/
namespace CM.Whole.Priority
open SpanIG InlineGrammar

def stack (s : State) : List Bool := s.brackets.map (fun _ => true) ++ [false]

theorem stack_eq (s : State) : stack s = active s :: (stack s).tail := by
  unfold stack active
  cases s.brackets <;> rfl

def update (k : Kind) (top : Bool) : List Bool :=
  match k with
  | .link | .image => [true,top]
  | .close => []
  | _ => [top]

theorem effect {s t : State} {k : Kind} (h : perform k s = some t) :
    stack t = update k (active s) ++ (stack s).tail := by
  cases k with
  | close =>
    change closeBracket s = _ at h
    unfold closeBracket at h
    split at h
    · split at h
      · rename_i b older hb
        simp only [stack,hb,List.map_cons,List.cons_append,List.tail_cons]
        dsimp only at h
        split at h
        · cases h; rfl
        · split at h <;> cases h <;> rfl
      · contradiction
    · contradiction
  | link | image =>
    simp only [perform,openBracket] at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,rfl⟩ := h
      exact congrArg (true :: ·) (stack_eq s)
    · contradiction
  | escape =>
    change escapeRule s = _ at h
    unfold escapeRule at h
    split at h
    · split at h
      · cases h; exact stack_eq s
      · simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at h
        obtain ⟨_,_,rfl⟩ := h
        exact stack_eq s
    · contradiction
  | code =>
    change codeRule s = _ at h
    unfold codeRule at h
    split at h
    · split at h
      split at h <;> cases h <;> exact stack_eq s
    · contradiction
  | br =>
    change breakRule s = _ at h
    unfold breakRule at h
    split at h
    split at h
    · cases h; exact stack_eq s
    · contradiction
  | text =>
    change textRule s = _ at h
    unfold textRule at h
    split at h
    · cases h; exact stack_eq s
    · contradiction
  | auto | html | entity | delim =>
    simp only [perform,autoRule,htmlRule,entityRule,delimiterRule] at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,
        Prod.exists] at h
      first
      | obtain ⟨_,_,_,_,rfl⟩ := h; exact stack_eq s
      | obtain ⟨_,_,_,rfl⟩ := h; exact stack_eq s
      | obtain ⟨_,_,rfl⟩ := h; exact stack_eq s
    · contradiction

private def bits := [false,true]
private theorem all_bits (x : Bool) : x ∈ bits := by cases x <;> decide
private theorem all_kinds (k : Kind) : k ∈ priority := by cases k <;> decide

private def alphabet : List Token :=
  (ExtRefs.functions bits false priority).flatMap fun v => priority.map (v,·)

private theorem all_tokens (x : Token) : x ∈ alphabet := by
  obtain ⟨v,k⟩ := x
  exact List.mem_flatMap.mpr ⟨v,ExtRefs.functions_all bits all_bits _ priority all_kinds _,
    List.mem_map.mpr ⟨k,all_kinds _,rfl⟩⟩

abbrev R := IG.StackExt.Rule Bool Bool Token

def beginRule : R := ⟨false,[],[false],[.inl true]⟩
def endRule : R := ⟨true,[],[],[]⟩
def stepRule (b : Bool) (t : Token) : R :=
  ⟨true,[b],update t.2 b,[.inr t,.inl true]⟩

def syntaxIG : IG.StackExt.Grammar Bool Bool Token :=
  ⟨false,beginRule :: endRule :: bits.flatMap fun b =>
    (alphabet.filter (fun t => winner t.1 b == some t.2)).map (stepRule b)⟩

def grammar := syntaxIG.compile

theorem rules_iff (r : R) : r ∈ syntaxIG.rules ↔
    r = beginRule ∨ r = endRule ∨ ∃ (b : Bool) (t : Token), winner t.1 b = some t.2 ∧ stepRule b t = r := by
  simp [syntaxIG,List.mem_flatMap,List.mem_map,List.mem_filter,all_bits,all_tokens]


private theorem invert {x σ w} (d : syntaxIG.Derives x σ w) :
    ∃ (r : R) (s : List Bool), r ∈ syntaxIG.rules ∧ x = r.lhs ∧
      σ = r.consume ++ s ∧ syntaxIG.Expands (r.produce ++ s) r.rhs w := by
  cases d with
  | replace h c => exact ⟨_,_,h,rfl,rfl,c⟩

private theorem single {s : List Bool} {w} :
    syntaxIG.Expands s [.inl true] w ↔ syntaxIG.Derives true s w := by
  constructor
  · intro h
    cases h with
    | child h rest => cases rest; simpa using h
  · intro h
    simpa using (IG.StackExt.Grammar.Expands.child h .nil)

theorem starts (w : List Token) :
    grammar.Generates w ↔ syntaxIG.Derives true [false] w := by
  rw [grammar,IG.StackExt.Grammar.compile_iff]
  change syntaxIG.Derives false [] w ↔ _
  constructor
  · intro h
    obtain ⟨r,s,hr,hx,hs,c⟩ := invert h
    rcases (rules_iff r).mp hr with rfl|rfl|⟨b,t,_,rfl⟩
    · change [] = s at hs
      subst s
      exact single.mp c
    · contradiction
    · contradiction
  · intro h
    exact IG.StackExt.Grammar.Derives.replace (s := [])
      ((rules_iff beginRule).mpr (.inl rfl)) (single.mpr h)

theorem stop (σ : List Bool) : syntaxIG.Derives true σ [] :=
  .replace (s := σ) ((rules_iff endRule).mpr (.inr (.inl rfl))) .nil

theorem read (v : Trials) (k : Kind) (b : Bool) (σ : List Bool) (w : List Token) :
    syntaxIG.Derives true (b :: σ) ((v,k) :: w) ↔
    winner v b = some k ∧ syntaxIG.Derives true (update k b ++ σ) w := by
  constructor
  · intro d
    obtain ⟨r,s,hr,hx,hs,c⟩ := invert d
    rcases (rules_iff r).mp hr with rfl|rfl|⟨b',t,ht,rfl⟩
    · contradiction
    · cases c
    · change b :: σ = b' :: s at hs
      obtain ⟨rfl,rfl⟩ := List.cons.inj hs
      cases c with
      | terminal rest => exact ⟨ht,single.mp rest⟩
  · rintro ⟨hit,d⟩
    exact .replace (s := σ)
      ((rules_iff (stepRule b (v,k))).mpr (.inr (.inr ⟨b,(v,k),hit,rfl⟩)))
      (.terminal (single.mpr d))


/-- The ordering of the candidates is deliberately absent here. -/
inductive Path : State → Actions → List Token → State → Prop where
  | done {s : State} (empty : s.rest = []) : Path s [] [] s
  | step {s u t : State} {k n ks w} (hit : perform k s = some u)
      (width : s.rest.length = n + u.rest.length) (tail : Path u ks w t) :
      Path s ((k,n) :: ks) ((trials s.rest,k) :: w) t

theorem Path.functional {s a w z t u} (h : Path s a w t) (e : Path s a z u) :
    w = z ∧ t = u := by
  induction h generalizing z u with
  | done _ => cases e; exact ⟨rfl,rfl⟩
  | step hit _ _ ih =>
    cases e with
    | step hit' _ tail =>
      obtain rfl := Option.some.inj (hit.symm.trans hit')
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Path.ordered_iff {s a w t} (h : Path s a w t) :
    syntaxIG.Derives true (stack s) w ↔ replay a s = some t := by
  induction h with
  | done empty =>
    exact iff_of_true (stop _) ((replay_nil _ _).mpr ⟨empty,rfl⟩)
  | @step s u t k n ks w hit width _ ih =>
    rw [stack_eq s,read,← effect hit,ih,replay_step]
    constructor
    · rintro ⟨ok,tail⟩
      exact ⟨u,(selected_iff ..).mpr ⟨ok,hit⟩,width,tail⟩
    · rintro ⟨v,sel,_,tail⟩
      obtain ⟨ok,success⟩ := (selected_iff ..).mp sel
      obtain rfl := Option.some.inj (hit.symm.trans success)
      exact ⟨ok,tail⟩

theorem Path.generates_iff {s a w t} (h : Path s a w t) (empty : s.brackets = []) :
    grammar.Generates w ↔ replay a s = some t := by
  rw [starts,← h.ordered_iff]
  simp [stack,empty]

theorem replay_path {s t : State} {a} (h : replay a s = some t) :
    ∃ w, Path s a w t := by
  induction a generalizing s with
  | nil =>
    obtain ⟨empty,rfl⟩ := (replay_nil ..).mp h
    exact ⟨[],.done empty⟩
  | cons x xs ih =>
    obtain ⟨k,n⟩ := x
    obtain ⟨u,ok,len,e⟩ := (replay_step ..).mp h
    obtain ⟨w,d⟩ := ih e
    exact ⟨_,.step ((selected_iff ..).mp ok).2 len d⟩

theorem replay_iff (s t : State) (a : Actions) (empty : s.brackets = []) :
    replay a s = some t ↔ ∃ w, Path s a w t ∧ grammar.Generates w := by
  constructor
  · intro h
    obtain ⟨w,d⟩ := replay_path h
    exact ⟨w,d,(d.generates_iff empty).mpr h⟩
  · rintro ⟨w,d,gen⟩
    exact (d.generates_iff empty).mp gen

/-- Every source and inherited reference environment has a unique transcript
selected from all complete successful paths by the same fixed grammar. -/
theorem accepted_unique (s : State) (empty : s.brackets = []) :
    ∃ a w, (Path s a w (scan s.rest.length s) ∧ grammar.Generates w) ∧
      ∀ b z t, Path s b z t → grammar.Generates z →
        b = a ∧ z = w ∧ t = scan s.rest.length s := by
  obtain ⟨a,ok,unique⟩ := replay_total s
  obtain ⟨w,d,g⟩ := (replay_iff _ _ _ empty).mp ok
  refine ⟨a,w,⟨d,g⟩,?_⟩
  intro b z t e gz
  obtain ⟨rfl,rfl⟩ := unique _ _ ((e.generates_iff empty).mp gz)
  exact ⟨rfl,(e.functional d).1,rfl⟩

theorem actual_inlines (refs : Refs) (src : String) (xs : List Inline) :
    inlines refs src = xs ↔
    ∃ a w t, Path {refs,rest := src.toList} a w t ∧ grammar.Generates w ∧
      resolve t.items = xs := by
  let s : State := {refs,rest := src.toList}
  obtain ⟨a,w,⟨d,g⟩,unique⟩ := accepted_unique s rfl
  constructor
  · intro h
    exact ⟨a,w,_,d,g,h⟩
  · rintro ⟨b,z,t,e,gz,h⟩
    rw [(unique b z t e gz).2.2] at h
    exact h

/-- Certificate replay now has an exact decomposition into the original
projected-IG check, the path of individual actions, and IG priority. -/
theorem execute_iff (refs : Refs) (src : String) (cert : Cert) (xs : List Inline) (n : Nat) :
    SpanIG.execute refs src cert = some (xs,n) ↔
      SpanIG.grammar.check cert (src.toList.map tokenize) = true ∧
      ∃ w t, Path {refs,rest := src.toList} (actions cert) w t ∧ grammar.Generates w ∧
        resolve t.items = xs ∧ cert.length = n := by
  simp only [SpanIG.execute,IG.Table.check_eq,Option.bind_eq_bind,Option.bind_eq_some,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ok,t,hit,h⟩
    obtain ⟨w,d,gen⟩ := (replay_iff _ _ _ rfl).mp hit
    exact ⟨by simpa [guard] using ok,w,t,d,gen,h⟩
  · rintro ⟨ok,w,t,d,gen,h⟩
    exact ⟨(),by simp [guard]; exact ok,t,(d.generates_iff rfl).mp gen,h⟩

end CM.Whole.Priority
