import CM.Ext.Delim
import CM.Ext.Look

/-!
# Nearest compatible opener as a regular test on a marked stack

The runtime stack is serialized newest first. An annotator marks a
candidate opener. A right-to-left DFA verifies that the marked opener is
compatible and that nothing before it is compatible. The certificate
includes the candidate position, while the DFA stores only three states.

This checks one matching decision on a stack of already summarized runs.
It does not produce the stack or iterate emphasis reductions.
-/
namespace CM.ExtDelim
open InlineGrammar

/-- All delimiter nodes carry one of the two allowed markers. -/
def Valid (s : Stack) : Prop := ∀ a, Item.run a ∈ s → Legal a

theorem valid_tail {x : Item} {s : Stack} (h : Valid (x :: s)) : Valid s :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

inductive Cell where
  | skip
  | run (a : Summary)
  | selected (a : Summary)
  deriving Repr, DecidableEq

def cell : Item → Cell
  | .node _ => .skip
  | .run a => .run (summary a)

def annotated (pre : Stack) (a : Delim) (post : Stack) : List Cell :=
  pre.map cell ++ .selected (summary a) :: post.map cell

/-- No selected run, a valid selection, or an invalid selection. -/
inductive Status where
  | noneYet | good | bad
  deriving Repr, DecidableEq

def step (c : Summary) : Cell → Status → Status
  | .selected a, .noneYet => if agrees a c then .good else .bad
  | .selected _, _ => .bad
  | .run a, .good => if agrees a c then .bad else .good
  | _, q => q

def machine (c : Summary) : IG.Look.DFA Status Cell where
  states := [.noneYet,.good,.bad]
  all := by intro q; cases q <;> simp
  step := step c
  eof := .noneYet

def accept : Status → Bool
  | .good => true
  | _ => false

theorem no_selection (c : Summary) (s : Stack) :
    (machine c).run (s.map cell) = .noneYet := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,IG.Look.DFA.run_cons,ih]
    cases x <;> rfl

private theorem nearest_lt {c a : Delim} {body out : List Inline} {ys xs : Stack}
    (h : nearest c body xs = some (a,out,ys)) : ys.length < xs.length := by
  induction xs generalizing body with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.length_cons]
    cases x with
    | node v => exact Nat.lt.step (ih h)
    | run b =>
      rw [nearest] at h
      split at h
      · cases h; omega
      · exact Nat.lt.step (ih h)

private theorem run_before (a c : Summary) (q : Status) :
    accept (step c (.run a) q) = true ↔ agrees a c = false ∧ accept q = true := by
  cases q <;> cases h : agrees a c <;> simp [step,h,accept]

/-- The test identifies the exact occurrence. This remains true when
the stack contains many identical delimiter summaries. The theorem
also identifies the literalized body and the untouched stack suffix. -/
theorem nearest_iff (c : Delim) (hc : Legal c) (pre : Stack) (a : Delim)
    (ha : Legal a) (post : Stack) (body : List Inline) (hp : Valid pre) :
    accept ((machine (summary c)).run (annotated pre a post)) = true ↔
      nearest c body (pre ++ .run a :: post) =
        some (a, pre.reverse.map yieldNode ++ body,post) := by
  induction pre generalizing body with
  | nil =>
    rw [annotated, List.map_nil,List.nil_append,IG.Look.DFA.run_cons,no_selection,
      List.nil_append,List.reverse_nil,List.map_nil,List.nil_append,nearest,compatible_eq ha hc]
    change accept (if agrees (summary a) (summary c) then .good else .bad) = true ↔ _
    cases eq : agrees (summary a) (summary c)
    · simp only [Bool.false_eq_true,↓reduceIte]
      constructor
      · intro e; contradiction
      · intro h
        exact False.elim ((Nat.lt_irrefl _) (nearest_lt h))
    · simp [accept]
  | cons x xs ih =>
    rw [show annotated (x :: xs) a post = cell x :: annotated xs a post from rfl,
        IG.Look.DFA.run_cons, List.cons_append, List.reverse_cons, List.map_append,
        List.map_singleton, List.append_assoc,List.singleton_append]
    cases x with
    | node v => exact ih (v :: body) (valid_tail hp)
    | run b =>
      have hb := hp b (by simp)
      change accept (step _ (.run _) _) = true ↔ _
      rw [run_before, nearest, compatible_eq hb hc]
      cases e : agrees (summary b) (summary c)
      · simpa using ih (yieldNode (.run b) :: body) (valid_tail hp)
      · have ne : xs ++ Item.run a :: post ≠ post := by
          intro h
          have len := congrArg List.length h
          simp at len
          omega
        simp [ne]

/-- For every IG over the annotated alphabet, enforcing this particular
decision still yields an IG with exactly the required marked words. -/
theorem nearest_intersect_iff {N F : Type} (g : IG.Grammar N F Cell)
    (c : Delim) (hc : Legal c) (pre : Stack) (a : Delim) (ha : Legal a)
    (post : Stack) (body : List Inline) (hp : Valid pre) :
    (IG.Look.intersect g (machine (summary c)) accept).Generates (annotated pre a post) ↔
      g.Generates (annotated pre a post) ∧
      nearest c body (pre ++ .run a :: post) =
        some (a, pre.reverse.map yieldNode ++ body,post) := by
  rw [IG.Look.intersect_iff, nearest_iff c hc pre a ha post body hp]


/-- Conversely the result of a successful runtime search determines
a valid cut with a mark on precisely that opener. -/
theorem nearest_complete {c a : Delim} {body out : List Inline} {xs post : Stack}
    (hc : Legal c) (hx : Valid xs) (h : nearest c body xs = some (a,out,post)) :
    ∃ pre, xs = pre ++ .run a :: post ∧
      out = pre.reverse.map yieldNode ++ body ∧
      accept ((machine (summary c)).run (annotated pre a post)) = true := by
  have shape : ∃ pre, xs = pre ++ .run a :: post ∧
      out = pre.reverse.map yieldNode ++ body := by
    clear hx
    induction xs generalizing body with
    | nil => contradiction
    | cons x xs ih =>
      have extend (e : nearest c (yieldNode x :: body) xs = some (a,out,post)) :
          ∃ pre, x :: xs = pre ++ .run a :: post ∧
            out = pre.reverse.map yieldNode ++ body := by
        obtain ⟨pre,rfl,eq⟩ := ih e
        exact ⟨x :: pre,rfl,by simp [eq]⟩
      cases x with
      | node _ => exact extend h
      | run d =>
        rw [nearest] at h
        split at h
        · cases h; exact ⟨[], rfl, rfl⟩
        · exact extend h
  obtain ⟨pre,rfl,rfl⟩ := shape
  have ha := hx a (by simp)
  have hp : Valid pre := fun d hd => hx d (List.mem_append_left _ hd)
  exact ⟨pre,rfl,rfl,(nearest_iff c hc pre a ha post body hp).mpr h⟩

/-- A two-state test also handles the case in which no opener exists. -/
def unmatched (c : Summary) : IG.Look.DFA Bool Cell where
  states := [true,false]
  all := by intro q; cases q <;> simp
  eof := true
  step t ok := match t with
    | .skip => ok
    | .run d => !agrees d c && ok
    | .selected _ => false

theorem unmatched_iff (c : Delim) (hc : Legal c) (xs : Stack) (body : List Inline)
    (hx : Valid xs) :
    (unmatched (summary c)).run (xs.map cell) = true ↔ nearest c body xs = none := by
  induction xs generalizing body with
  | nil => simp [IG.Look.DFA.run,unmatched,nearest]
  | cons x xs ih =>
    rw [List.map_cons, IG.Look.DFA.run_cons]
    cases x with
    | node v => exact ih (v :: body) (valid_tail hx)
    | run a =>
      have ha := hx a (by simp)
      change (!agrees (summary a) (summary c) && _) = true ↔ _
      rw [nearest, compatible_eq ha hc]
      cases e : agrees (summary a) (summary c)
      · simpa using ih (yieldNode (.run a) :: body) (valid_tail hx)
      · simp

theorem unmatched_intersect_iff {N F : Type} (g : IG.Grammar N F Cell)
    (c : Delim) (hc : Legal c) (xs : Stack) (body : List Inline) (hx : Valid xs) :
    (IG.Look.intersect g (unmatched (summary c)) id).Generates (xs.map cell) ↔
      g.Generates (xs.map cell) ∧ nearest c body xs = none := by
  rw [IG.Look.intersect_iff,id_eq,unmatched_iff c hc xs body hx]

end CM.ExtDelim
