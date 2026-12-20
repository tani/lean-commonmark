import CM.Indexed

/-!
# Word homomorphisms and erasure of annotations

An individual terminal may emit an arbitrary finite string, including
the empty word. The translation leaves the index operations untouched.
The reverse proof recovers a *source derivation* by following the chosen
rules. It never needs to decode the output uniquely.
-/

namespace CM.IG.Hom

variable {N F T A : Type} (g : Grammar N F T) (h : T → List A)

def form : Form N T → Form N A
  | [] => []
  | .inl x :: rhs => .inl x :: form rhs
  | .inr t :: rhs => (h t).map Sum.inr ++ form rhs

def translate : Rule N F T → Rule N F A
  | .copy x rhs => .copy x (form h rhs)
  | .push x y f => .push x y f
  | .pop x f rhs => .pop x f (form h rhs)

def compile : Grammar N F A :=
  ⟨g.start,g.rules.map (translate h)⟩

private theorem prepend {k : Grammar N F A} {s rhs w} (p : List A)
    (d : k.Expands s rhs w) :
    k.Expands s (p.map Sum.inr ++ rhs) (p ++ w) := by
  induction p with
  | nil => exact d
  | cons a as ih => exact .terminal ih

theorem complete {x s u} (d : g.Derives x s u) :
    (compile g h).Derives x s (u.flatMap h) := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s u _ => (compile g h).Derives x s (u.flatMap h))
    (motive_2 := fun s rhs u _ => (compile g h).Expands s (form h rhs) (u.flatMap h))
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s u mem _ ih
    exact .copy (List.mem_map.mpr ⟨_,mem,rfl⟩) ih
  · intro x y f s u mem _ ih
    exact .push (List.mem_map.mpr ⟨_,mem,rfl⟩) ih
  · intro x f rhs s u mem _ ih
    exact .pop (List.mem_map.mpr ⟨_,mem,rfl⟩) ih
  · intro s
    exact .nil
  · intro t rhs s u _ ih
    rw [form,List.flatMap_cons]
    exact prepend (h t) ih
  · intro x rhs s u v _ _ ih1 ih2
    rw [form,List.flatMap_append]
    exact .child ih1 ih2

/-- During inversion each nonterminal already has a source derivation.
Terminals are still on the output alphabet until the translated rule is
identified. This separation allows an arbitrary number of erased letters. -/
private inductive Children (s : List F) : Form N A → List A → Prop where
  | nil : Children s [] []
  | terminal {a rhs w} : Children s rhs w → Children s (.inr a :: rhs) (a :: w)
  | child {x rhs u w} : g.Derives x s u → Children s rhs w →
      Children s (.inl x :: rhs) (u.flatMap h ++ w)

private theorem split {s rhs w} (p : List A)
    (d : Children g h s (p.map Sum.inr ++ rhs) w) :
    ∃ v, Children g h s rhs v ∧ p ++ v = w := by
  induction p generalizing w with
  | nil => exact ⟨_,d,rfl⟩
  | cons a as ih =>
    rw [List.map_cons,List.cons_append] at d
    cases d with
    | terminal tail =>
      obtain ⟨v,hv,rfl⟩ := ih tail
      exact ⟨v,hv,rfl⟩

private theorem restore {s rhs w} (d : Children g h s (form h rhs) w) :
    ∃ u, g.Expands s rhs u ∧ u.flatMap h = w := by
  induction rhs generalizing w with
  | nil => rw [form] at d; cases d; exact ⟨[],.nil,rfl⟩
  | cons sym rhs ih =>
    cases sym with
    | inr t =>
      rw [form] at d
      obtain ⟨v,hv,rfl⟩ := split g h (h t) d
      obtain ⟨u,hu,rfl⟩ := ih hv
      exact ⟨t :: u,.terminal hu,List.flatMap_cons⟩
    | inl x =>
      rw [form] at d
      cases d with
      | child dx tail =>
        obtain ⟨v,hv,rfl⟩ := ih tail
        exact ⟨_,.child dx hv,List.flatMap_append⟩

theorem sound {x s w} (d : (compile g h).Derives x s w) :
    ∃ u, g.Derives x s u ∧ u.flatMap h = w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => ∃ u, g.Derives x s u ∧ u.flatMap h = w)
    (motive_2 := fun s rhs w _ => Children g h s rhs w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s w mem _ ih
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    cases r <;> simp only [translate] at eq <;> cases eq
    obtain ⟨u,hu,rfl⟩ := restore g h ih
    exact ⟨u,.copy hr hu,rfl⟩
  · intro x y f s w mem _ ih
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    cases r <;> simp only [translate] at eq <;> cases eq
    obtain ⟨u,hu,rfl⟩ := ih
    exact ⟨u,.push hr hu,rfl⟩
  · intro x f rhs s w mem _ ih
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    cases r <;> simp only [translate] at eq <;> cases eq
    obtain ⟨u,hu,rfl⟩ := restore g h ih
    exact ⟨u,.pop hr hu,rfl⟩
  · intro s
    exact .nil
  · intro a rhs s w _ ih
    exact .terminal ih
  · intro x rhs s u w _ _ ih1 ih2
    obtain ⟨v,hv,rfl⟩ := ih1
    exact .child hv ih2

theorem derives_iff (x : N) (s : List F) (w : List A) :
    (compile g h).Derives x s w ↔ ∃ u, g.Derives x s u ∧ u.flatMap h = w := by
  refine ⟨sound g h, ?_⟩
  rintro ⟨u,hu,rfl⟩
  exact complete g h hu

theorem compile_iff (w : List A) :
    (compile g h).Generates w ↔ ∃ u, g.Generates u ∧ u.flatMap h = w :=
  derives_iff g h g.start [] w

end CM.IG.Hom
