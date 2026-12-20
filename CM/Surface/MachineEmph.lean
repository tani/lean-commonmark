import CM.Surface.Machine
import CM.Surface.Safe
import CM.Inline

/-!
# LIFO behavior of the emphasis resolver on pure singleton roles

A closer can skip an incompatible opener. In that case the marker goes
into the body as literal text and the safety test remains false from
that point on. The same persistent rejection applies to an unmatched
closer. This gives a partial-stack simulation even for failing inputs.
-/
namespace CM.Surface.Machine
open InlineGrammar

def marker (b : Bool) : Char := if b then '_' else '*'
def opener (b : Bool) : Delim := ⟨marker b,1,1,true,false⟩
def closer (b : Bool) : Delim := ⟨marker b,1,1,false,true⟩

/-- Items are in document order. The bracket-counter operations are
independent of the stack test. They can emit arbitrarily many safe nodes. -/
inductive Tape : List Op → Stack → Prop where
  | nil : Tape [] []
  | node {ops xs v} (clean : safe v = true) (tail : Tape ops xs) :
      Tape ops (.node v :: xs)
  | push {ops xs} (c : Bool) (tail : Tape ops xs) :
      Tape (.push c :: ops) (.run (opener c) :: xs)
  | pop {ops xs} (c : Bool) (tail : Tape ops xs) :
      Tape (.pop c :: ops) (.run (closer c) :: xs)
  | inc {ops xs} (tail : Tape ops xs) : Tape (.inc :: ops) xs
  | dec {ops xs} (tail : Tape ops xs) : Tape (.dec :: ops) xs
  | zero {ops xs} (tail : Tape ops xs) : Tape (.zero :: ops) xs

theorem Tape.append {ops xs more ys} (h : Tape ops xs) (g : Tape more ys) :
    Tape (ops ++ more) (xs ++ ys) := by
  induction h with
  | nil => exact g
  | node clean _ ih => exact .node clean ih
  | push c _ ih => exact .push c ih
  | pop c _ ih => exact .pop c ih
  | inc _ ih => exact .inc ih
  | dec _ ih => exact .dec ih
  | zero _ ih => exact .zero ih


private theorem finish (s : Stack) (out : List CM.Inline) :
    safeList (s.foldl (fun ys t => yieldNode t :: ys) out) = true ↔
      safeList out = true ∧ ∀ x ∈ s, safe (yieldNode x) = true := by
  induction s generalizing out with
  | nil => simp
  | cons x s ih =>
    rw [List.foldl_cons,ih,safeList,Bool.and_eq_true,List.forall_mem_cons]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨⟨a,b⟩,c⟩⟩

/- Persistence of bad nodes does not need any restriction on the delimiter
widths or their flanking roles. -/
private def Quiet (s : Stack) : Prop :=
  ∀ v, Item.node v ∈ s → safe v = true

private theorem Quiet.tail {x s} (h : Quiet (x :: s)) : Quiet s :=
  fun v e => h v (List.mem_cons_of_mem x e)

private theorem Quiet.node {v s} (h : Quiet s) (hv : safe v = true) :
    Quiet (.node v :: s) := by
  intro w e
  rcases List.mem_cons.mp e with eq|mem
  · cases eq; exact hv
  · exact h w mem

private theorem Quiet.run {d s} (h : Quiet s) : Quiet (.run d :: s) :=
  fun v e => h v (by simpa using e)

private theorem quiet_nearest {d a body out s rest}
    (h : nearest d body s = some (a,out,rest)) (hb : safeList out = true) (hr : Quiet rest) :
    safeList body = true ∧ Quiet s := by
  induction s generalizing body with
  | nil => contradiction
  | cons x s ih =>
    cases x with
    | node v =>
      obtain ⟨hv,hs⟩ := ih (body := v :: body) h
      rw [safeList,Bool.and_eq_true] at hv
      exact ⟨hv.2,hs.node hv.1⟩
    | run b =>
      rw [nearest] at h
      split at h
      · cases h; exact ⟨hb,hr.run⟩
      · obtain ⟨hv,hs⟩ := ih h
        rw [safeList,Bool.and_eq_true] at hv
        exact ⟨hv.2,hs.run⟩

private theorem quiet_pair {a : Delim} {body : List CM.Inline} {rest : Stack}
    {double : Bool} {n : Nat}
    (h : Quiet (.node (if double then .strong body else .emph body) ::
      if a.left > n then .run { a with left := a.left - n } :: rest else rest)) :
    safeList body = true ∧ Quiet rest := by
  constructor
  · have b := h _ (List.mem_cons_self ..)
    cases double <;> exact b
  · have q := h.tail
    split at q
    · exact q.tail
    · exact q

private theorem quiet_close (s : Stack) (d : Delim) (h : Quiet (closeRun s d)) : Quiet s := by
  rw [closeRun] at h
  split at h
  · exact h.tail
  · rename_i a body rest hit
    split at h
    · exact h.tail
    · rename_i double e
      let n := if double then 2 else 1
      let paired := Item.node (if double then .strong body else .emph body) ::
        (if a.left > n then Item.run {a with left := a.left - n} :: rest else rest)
      have done : Quiet paired := by
        by_cases lt : d.left > n
        · apply quiet_close paired {d with left := d.left - n}
          simpa only [n,paired,if_pos lt] using h
        · simpa only [n,paired,if_neg lt] using h
      have p := quiet_pair done
      exact (quiet_nearest hit p.1 p.2).2
termination_by d.left
decreasing_by
  split <;> omega

private theorem quiet_fold (s xs : Stack) (h : Quiet (xs.foldl reduceItem s)) :
    Quiet s ∧ Quiet xs := by
  induction xs generalizing s with
  | nil => exact ⟨h,fun _ e => by contradiction⟩
  | cons x xs ih =>
    obtain ⟨b,c⟩ := ih (reduceItem s x) h
    cases x with
    | node v =>
      change Quiet (.node v :: s) at b
      exact ⟨b.tail,c.node (b v (List.mem_cons_self ..))⟩
    | run d =>
      refine ⟨?_,c.run⟩
      rw [reduceItem] at b
      split at b
      · exact quiet_close _ _ b
      · exact b.tail

theorem reject_node {xs : Stack} {v : CM.Inline} (h : Item.node v ∈ xs)
    (bad : safe v = false) : safeList (resolve xs) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have q : Quiet (xs.reverse.foldl reduceItem []) :=
    fun t ht => ((finish _ _).mp ok).2 (.node t) ht
  have e := (quiet_fold [] xs.reverse q).2 v (List.mem_reverse.mpr h)
  rw [bad] at e
  contradiction


/-- Only the roles of the unresolved runs are constrained. A bad
subtree can occur at any depth, and is represented by failure. -/
private inductive Plain : Stack → Prop where
  | nil : Plain []
  | node {s} (v : CM.Inline) (tail : Plain s) : Plain (.node v :: s)
  | push {s} (b : Bool) (tail : Plain s) : Plain (.run (opener b) :: s)
  | pop {s} (b : Bool) (tail : Plain s) : Plain (.run (closer b) :: s)

/-- A failed stack state is absorbing. -/
private def codes : Stack → Option (List Bool)
  | [] => some []
  | .node v :: xs => if safe v then codes xs else none
  | .run d :: xs =>
    if d.opens then (codes xs).map ((d.marker == '_') :: ·) else none

private theorem codes_push (b : Bool) (s : Stack) :
    codes (.run (opener b) :: s) = (codes s).map (b :: ·) := by
  cases b <;> rfl

private theorem codes_clean {s : Stack} (h : Plain s) :
    codes s = some [] ↔ ∀ x ∈ s, safe (yieldNode x) = true := by
  induction h with
  | nil => simp [codes]
  | node v _ ih =>
    rw [codes,List.forall_mem_cons,yieldNode]
    cases hv : safe v <;> simp [hv,ih]
  | @push s b _ _ =>
    rw [codes_push,List.forall_mem_cons]
    have bad : safe (yieldNode (.run (opener b))) = false := by cases b <;> rfl
    simp [bad]
  | @pop s b _ _ =>
    rw [codes,List.forall_mem_cons]
    have bad : safe (yieldNode (.run (closer b))) = false := by cases b <;> rfl
    rw [bad]
    simp [closer]

private def popCode (c : Bool) : Option (List Bool) → Option (List Bool)
  | none => none
  | some xs => if xs.head? = some c then some xs.tail else none

private theorem pop_push (b c : Bool) (s : Stack) :
    popCode c (codes (.run (opener b) :: s)) = if b = c then codes s else none := by
  rw [codes_push]
  cases codes s <;> simp [popCode]

private theorem incompatible (b c : Bool) : compatible (closer b) (closer c) = false := rfl

private theorem matches_opener (b c : Bool) :
    compatible (opener b) (closer c) = decide (b = c) := by
  cases b <;> cases c <;> rfl

private inductive Found (c : Bool) :
    Option (List Bool) → Option (Delim × List CM.Inline × Stack) → Prop where
  | miss : Found c none none
  | hit {children s} (h : Plain s) :
    Found c (if safeList children then codes s else none) (some (opener c,children,s))

/-- Skipping any delimiter leaves an unsafe singleton *inside* the
constituent. This is why looking for a deeper opener cannot turn a
failed LIFO test into a successful one. -/
private theorem find_opener {s : Stack} (hs : Plain s) (c : Bool) (body : List CM.Inline) :
    Found c (if safeList body then popCode c (codes s) else none)
      (nearest (closer c) body s) := by
  induction hs generalizing body with
  | nil =>
    have eq : popCode c (codes []) = none := rfl
    simp only [eq,ite_self,nearest]
    exact .miss
  | @node s v _ ih =>
    have aux := ih (v :: body)
    rw [nearest,codes]
    rw [safeList] at aux
    cases h : safe v <;> simpa [h,popCode] using aux
  | @push s b hs ih =>
    rw [nearest,matches_opener,pop_push]
    by_cases e : b = c
    · subst b
      simp only [decide_true,↓reduceIte]
      exact .hit hs
    · have bad : safe (yieldNode (.run (opener b))) = false := by cases b <;> rfl
      have aux := ih (yieldNode (.run (opener b)) :: body)
      simpa [safeList,bad,e] using aux
  | @pop s b hs ih =>
    have bad : safe (yieldNode (.run (closer b))) = false := by cases b <;> rfl
    have failed : popCode c (codes (.run (closer b) :: s)) = none := rfl
    rw [nearest,incompatible,failed]
    have aux := ih (yieldNode (.run (closer b)) :: body)
    simpa [safeList,bad] using aux

private theorem close_step {s : Stack} (hs : Plain s) (c : Bool) :
    Plain (closeRun s (closer c)) ∧
      codes (closeRun s (closer c)) = popCode c (codes s) := by
  have f : Found c (popCode c (codes s)) (nearest (closer c) [] s) :=
    find_opener hs c []
  rw [closeRun]
  generalize nearest (closer c) [] s = found at f ⊢
  generalize popCode c (codes s) = result at f ⊢
  cases f with
  | miss => exact ⟨.pop c hs,rfl⟩
  | @hit kids tail h =>
    have pair : derive pairRules (opener c,closer c) = some false := rfl
    simp only [pair]
    exact ⟨.node (.emph kids) h,rfl⟩


private def resume (pending : Option (List Bool)) (ops : List Op) : Option (List Bool) :=
  pending.bind fun s => runStack s ops

private theorem resume_push (q : Option (List Bool)) (c : Bool) (ops : List Op) :
    resume (q.map (c :: ·)) ops = resume q (.push c :: ops) := by
  cases q <;> rfl

private theorem resume_pop (q : Option (List Bool)) (c : Bool) (ops : List Op) :
    resume (popCode c q) ops = resume q (.pop c :: ops) := by
  cases q with
  | none => rfl
  | some xs =>
    by_cases e : xs.head? = some c <;> simp [resume,popCode,e,runStack]

private theorem simulate {ops xs} (h : Tape ops xs) (s : Stack) (hs : Plain s) :
    Plain (xs.foldl reduceItem s) ∧
      codes (xs.foldl reduceItem s) = resume (codes s) ops := by
  induction h generalizing s with
  | nil =>
    refine ⟨hs,?_⟩
    rw [List.foldl_nil]
    cases codes s <;> rfl
  | @node ops xs v clean _ ih =>
    obtain ⟨hp,eq⟩ := ih _ (.node v hs)
    rw [codes,if_pos clean] at eq
    exact ⟨hp,eq⟩
  | push c _ ih =>
    obtain ⟨hp,eq⟩ := ih _ (.push c hs)
    rw [codes_push,resume_push] at eq
    exact ⟨hp,eq⟩
  | pop c _ ih =>
    obtain ⟨good,close⟩ := close_step hs c
    obtain ⟨hp,eq⟩ := ih _ good
    rw [close,resume_pop] at eq
    exact ⟨hp,eq⟩
  | inc _ ih | dec _ ih | zero _ ih =>
    obtain ⟨hp,eq⟩ := ih s hs
    refine ⟨hp,eq.trans ?_⟩
    cases codes s <;> rfl

/-- The actual resolver has no forbidden literal or link at any depth
exactly when all pushes are popped in LIFO order with the correct color. -/
theorem Tape.resolve_iff {ops xs} (h : Tape ops xs) :
    safeList (resolve xs.reverse) = true ↔ runStack [] ops = some [] := by
  obtain ⟨hp,eq⟩ := simulate h [] .nil
  change codes _ = runStack [] ops at eq
  rw [resolve,List.reverse_reverse,finish,← eq,codes_clean hp,safeList]
  simp

end CM.Surface.Machine
