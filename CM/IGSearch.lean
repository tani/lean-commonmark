import CM.Indexed

/-!
# Bounded leftmost search for finite indexed grammars

The budget counts production applications. A terminal is compared with the
current input immediately and consumes no budget. At each nonterminal the
search tries the finite grammar in order, skipping inapplicable rules and
stopping at the first successful continuation. The output is a replayable
preorder certificate for the independent checker in `CM.Indexed`.

Failure at one budget excludes only derivations up to that size. Iterating
over budgets is a semidecision procedure.
-/
namespace CM.IG.Grammar

variable {N F T : Type} [DecidableEq N] [DecidableEq F] [DecidableEq T]
variable (g : Grammar N F T)

private def advance (x : N) (s : List F) (q : Pending N F T) :
    Rule N F T → Option (Pending N F T)
  | .copy lhs rhs =>
      if x = lhs then some (instantiate s rhs ++ q) else none
  | .push lhs y f =>
      if x = lhs then some (.inl (y, f :: s) :: q) else none
  | .pop lhs f rhs =>
      match s with
      | [] => none
      | b :: tail =>
          if x = lhs ∧ b = f then some (instantiate tail rhs ++ q) else none

def searchFrom : Nat → Pending N F T → List T → Option (List (Rule N F T))
  | _, [], [] => some []
  | fuel, .inr t :: q, a :: w =>
      if a = t then searchFrom fuel q w else none
  | fuel+1, .inl (x,s) :: q, w =>
      g.rules.findSome? fun r =>
        (advance x s q r).bind fun p =>
          (searchFrom fuel p w).map (r :: ·)
  | _, _, _ => none
termination_by fuel q _ => (fuel, q.length)

/-- Find a leftmost derivation with at most `fuel` rule applications. -/
def search (fuel : Nat) (w : List T) : Option (List (Rule N F T)) :=
  g.searchFrom fuel [.inl (g.start, [])] w

private theorem checkFrom_step (r : Rule N F T) (cert : List (Rule N F T))
    (x : N) (s : List F) (q : Pending N F T) (w : List T) :
    g.checkFrom (r :: cert) (.inl (x,s) :: q) w = true ↔
      r ∈ g.rules ∧ ∃ p, advance x s q r = some p ∧ g.checkFrom cert p w = true := by
  cases r with
  | copy lhs rhs =>
    by_cases h : x = lhs <;> simp [checkFrom, checkFromBy, advance, h]
  | push lhs y f =>
    by_cases h : x = lhs <;> simp [checkFrom, checkFromBy, advance, h]
  | pop lhs f rhs =>
    cases s with
    | nil => simp [checkFrom, checkFromBy, advance]
    | cons b tail =>
      by_cases h : x = lhs ∧ b = f
      · obtain ⟨rfl,rfl⟩ := h
        simp [checkFrom, checkFromBy, advance]
      · simp only [checkFrom, checkFromBy, advance, if_neg h, decide_eq_false h]
        simp

theorem searchFrom_sound {fuel q w cert} (h : g.searchFrom fuel q w = some cert) :
    cert.length ≤ fuel ∧ g.checkFrom cert q w = true := by
  induction fuel, q, w using searchFrom.induct generalizing cert with
  | case1 fuel =>
    rw [searchFrom, Option.some.injEq] at h
    subst cert
    simp [checkFrom, checkFromBy]
  | case2 fuel q a w ih =>
    rw [searchFrom, if_pos rfl] at h
    simpa [checkFrom, checkFromBy] using ih h
  | case3 fuel t q a w ne =>
    simp [searchFrom, ne] at h
  | case4 fuel x s q w ih =>
    rw [searchFrom, List.findSome?_eq_some_iff] at h
    obtain ⟨l,r,u,eq,branch,_⟩ := h
    obtain ⟨p,hp,b⟩ := Option.bind_eq_some.mp branch
    obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some.mp b
    obtain ⟨bound,ok⟩ := ih p ht
    exact ⟨Nat.succ_le_succ bound, (g.checkFrom_step ..).mpr
      ⟨by simp [eq], p, hp, ok⟩⟩
  | case5 fuel q w h₁ h₂ h₃ =>
    rw [searchFrom.eq_4 _ _ _ _ h₃ h₁ h₂] at h
    contradiction

theorem searchFrom_complete {fuel q w cert} (bound : cert.length ≤ fuel)
    (ok : g.checkFrom cert q w = true) : (g.searchFrom fuel q w).isSome = true := by
  induction fuel, q, w using searchFrom.induct generalizing cert with
  | case1 fuel => simp [searchFrom]
  | case2 fuel q a w ih =>
    simp [searchFrom]
    exact ih bound (by simpa [checkFrom, checkFromBy] using ok)
  | case3 fuel t q a w ne => simp [checkFrom, checkFromBy, ne] at ok
  | case4 fuel x s q w ih =>
    cases cert with
    | nil => simp [checkFrom, checkFromBy] at ok
    | cons r tail =>
      obtain ⟨mem,p,hp,h⟩ := (g.checkFrom_step ..).mp ok
      have success := ih p (Nat.le_of_succ_le_succ bound) h
      rw [searchFrom]
      apply Option.isSome_iff_ne_none.mpr
      intro noneFound
      have failed := List.findSome?_eq_none_iff.mp noneFound r mem
      obtain ⟨cert',eq⟩ := Option.isSome_iff_exists.mp success
      simp [hp,eq] at failed
  | case5 fuel q w h₁ h₂ h₃ =>
    unfold checkFrom at ok
    rw [checkFromBy.eq_7 _ _ _ _ _ h₂ (fun _ => h₁)] at ok
    · contradiction
    · rintro r tail x s rest rfl eq
      cases fuel with
      | zero => simp at bound
      | succ n => exact h₃ n x s rest rfl eq

/-- Every returned certificate fits the budget and can be replayed. -/
theorem search_check {fuel w cert} (h : g.search fuel w = some cert) :
    cert.length ≤ fuel ∧ g.check cert w = true :=
  g.searchFrom_sound h

theorem search_sound {fuel w} (h : (g.search fuel w).isSome = true) : g.Generates w := by
  obtain ⟨cert,hc⟩ := Option.isSome_iff_exists.mp h
  exact g.check_sound (g.search_check hc).2

/-- The budget is exact even in the presence of ε-rules, ambiguity,
arbitrary push chains or cycles in the grammar. -/
theorem search_bounded_iff (fuel : Nat) (w : List T) :
    (g.search fuel w).isSome = true ↔
      ∃ cert, cert.length ≤ fuel ∧ g.check cert w = true := by
  constructor
  · intro h
    obtain ⟨cert,hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨cert,g.search_check hc⟩
  · rintro ⟨cert,bound,ok⟩
    exact g.searchFrom_complete bound ok

theorem search_mono {fuel fuel' : Nat} {w : List T} (le : fuel ≤ fuel')
    (h : (g.search fuel w).isSome = true) : (g.search fuel' w).isSome = true := by
  obtain ⟨cert,bound,ok⟩ := (g.search_bounded_iff fuel w).mp h
  exact (g.search_bounded_iff fuel' w).mpr ⟨cert, Nat.le_trans bound le, ok⟩

theorem search_complete {w} (d : g.Generates w) :
    ∃ fuel, (g.search fuel w).isSome = true := by
  obtain ⟨cert,ok⟩ := (g.check_iff w).mpr d
  exact ⟨cert.length, (g.search_bounded_iff _ _).mpr ⟨cert, Nat.le_refl _, ok⟩⟩

theorem search_iff (w : List T) :
    (∃ fuel, (g.search fuel w).isSome = true) ↔ g.Generates w :=
  ⟨fun ⟨_,h⟩ => g.search_sound h, g.search_complete⟩

end CM.IG.Grammar
