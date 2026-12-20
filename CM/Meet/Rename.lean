import CM.Sync.Union

/-!
# A common name space for ordinary indexed grammars

Only names mentioned in the finite syntax are numbered. No finiteness
or inhabitation assumptions on the ambient index type are needed. In
particular, an unused flag alphabet can even be empty.
-/
namespace CM.Meet
open IG

namespace Rename

variable {N F A : Type}

def calls : IG.Rule N F A → List N
  | .copy _ rhs | .pop _ _ rhs => rhs.filterMap Sum.getLeft?
  | .push _ y _ => [y]

def symbol : IG.Rule N F A → Option F
  | .copy .. => none
  | .push _ _ f | .pop _ f _ => some f

variable (g : Grammar N F A)

def names := g.start :: (g.rules.map Union.head ++ g.rules.flatMap calls)
def flags := g.rules.filterMap symbol

/-- One-sided injectivity. Any element outside the list is mapped to its
length and cannot collide with a position in the list. -/
private theorem uniqueIndex {X : Type} [DecidableEq X] (xs : List X) {a b : X}
    (mem : a ∈ xs) (e : xs.idxOf a = xs.idxOf b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases ha : x = a
    · subst x
      by_cases hb : a = b
      · exact hb
      · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr hb] at e
    · by_cases hb : x = b
      · subst b; simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ha] at e
      · apply ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ha))
        simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr ha,beq_eq_false_iff_ne.mpr hb] using e

variable [DecidableEq N] [DecidableEq F]

def name (x : N) : Nat := (names g).idxOf x
def flag (f : F) : Nat := (flags g).idxOf f

def grammar : Grammar Nat Nat A where
  start := name g g.start
  rules := g.rules.map (Union.lift (name g) (flag g))

@[simp] theorem rule_count : (grammar g).rules.length = g.rules.length := List.length_map _

omit [DecidableEq F] in
private theorem head_eq {r x} (m : r ∈ g.rules) (e : name g (Union.head r) = name g x) :
    Union.head r = x :=
  uniqueIndex (names g)
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem m))) e

omit [DecidableEq N] in
private theorem pop_eq {x f rhs k} (m : .pop x f rhs ∈ g.rules) (e : flag g f = flag g k) :
    f = k :=
  uniqueIndex (flags g) (List.mem_filterMap.mpr ⟨_,m,rfl⟩) e

private theorem forward {x s w} (d : g.Derives x s w) :
    (grammar g).Derives (name g x) (s.map (flag g)) w := by
  have into (r) (m : r ∈ g.rules) : Union.lift (name g) (flag g) r ∈ (grammar g).rules :=
    List.mem_map_of_mem m
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => (grammar g).Derives (name g x) (s.map (flag g)) w)
    (motive_2 := fun s rhs w _ => (grammar g).Expands (s.map (flag g)) (Union.form (name g) rhs) w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro _ _ _ _ m _ ih; exact .copy (into _ m) ih
  · intro _ _ _ _ _ m _ ih; exact .push (into _ m) ih
  · intro _ _ _ _ _ m _ ih; exact .pop (into _ m) ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ l r; exact .child l r

/-- To lift a derivation back, only rule heads and tested stack tops
must be distinguishable. Both are necessarily mentioned in the syntax. -/
private theorem backward {x s w}
    (d : (grammar g).Derives (name g x) (s.map (flag g)) w) : g.Derives x s w := by
  suffices h : ∀ y t, name g x = name g y → s.map (flag g) = t.map (flag g) →
      g.Derives y t w from h x s rfl rfl
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => ∀ y t, x = name g y → s = t.map (flag g) → g.Derives y t w)
    (motive_2 := fun s rhs w _ => ∀ t ts, s = t.map (flag g) → rhs = Union.form (name g) ts →
      g.Expands t ts w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · rintro _ _ _ _ mem _ ih y t rfl rfl
    obtain ⟨r,m,e⟩ := List.mem_map.mp mem
    cases r <;> simp only [Union.lift] at e <;> try contradiction
    obtain ⟨eq,rfl⟩ := IG.Rule.copy.inj e
    obtain rfl := head_eq g m eq
    exact .copy m (ih _ _ rfl rfl)
  · rintro _ _ _ _ _ mem _ ih y t rfl rfl
    obtain ⟨r,m,e⟩ := List.mem_map.mp mem
    cases r <;> simp only [Union.lift] at e <;> try contradiction
    obtain ⟨eq,rfl,rfl⟩ := IG.Rule.push.inj e
    obtain rfl := head_eq g m eq
    exact .push m (ih _ (_ :: t) rfl rfl)
  · rintro _ _ _ _ _ mem _ ih y t rfl et
    obtain ⟨r,m,e⟩ := List.mem_map.mp mem
    cases r <;> simp only [Union.lift] at e <;> try contradiction
    obtain ⟨eq,rfl,rfl⟩ := IG.Rule.pop.inj e
    obtain rfl := head_eq g m eq
    cases t with
    | nil => contradiction
    | cons k t =>
      obtain ⟨eq,rfl⟩ := List.cons.inj et
      obtain rfl := pop_eq g m eq
      exact .pop m (ih _ _ rfl rfl)
  · rintro _ t ts rfl eq
    cases ts <;> simp [Union.form] at eq
    exact .nil
  · rintro _ _ _ _ _ ih t ts rfl eq
    rcases ts with _|⟨b|b,ts⟩ <;> simp [Union.form,Sum.map] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .terminal (ih _ _ rfl rfl)
  · rintro _ _ _ _ _ _ _ l r t ts rfl eq
    rcases ts with _|⟨b|b,ts⟩ <;> simp [Union.form,Sum.map] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .child (l _ _ rfl rfl) (r _ _ rfl rfl)

theorem generates_iff (w : List A) : (grammar g).Generates w ↔ g.Generates w :=
  ⟨backward g (s := []),forward g⟩

end Rename

theorem indexed_nat {A : Type} {L : IG.Lang A} (h : IG.Indexed L) :
    ∃ g : IG.Grammar Nat Nat A, ∀ w, g.Generates w ↔ L w := by
  classical
  obtain ⟨_,_,g,hg⟩ := h
  exact ⟨Rename.grammar g,fun w => (Rename.generates_iff g w).trans (hg w)⟩

end CM.Meet
