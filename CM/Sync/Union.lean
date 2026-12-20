import CM.Sync.Meet

/-!
# Finite union of finite intersections of indexed languages

The product of the two finite lists of constraints implements distributivity.
The intersection over an empty list is the universal language, even when the
ambient alphabet is infinite. Each individual union uses two disjoint copies
of the original IGs and a fresh start symbol.
-/
namespace CM.IG
namespace Union

variable {N M F G T K H : Type}

def head : Rule N F T → N
  | .copy x _ | .push x .. | .pop x .. => x

variable (e : N → K) (f : F → H)

def form (u : Form N T) : Form K T := u.map (Sum.map e id)

def lift : Rule N F T → Rule K H T
  | .copy x rhs => .copy (e x) (form e rhs)
  | .push x y a => .push (e x) (e y) (f a)
  | .pop x a rhs => .pop (e x) (f a) (form e rhs)

@[simp] theorem head_lift (r : Rule N F T) : head (lift e f r) = e (head r) := by
  cases r <;> rfl

variable (a : Grammar N F T) (u : Grammar K H T)

private theorem complete (into : ∀ r ∈ a.rules, lift e f r ∈ u.rules)
    {x s w} (d : a.Derives x s w) : u.Derives (e x) (s.map f) w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => u.Derives (e x) (s.map f) w)
    (motive_2 := fun s rhs w _ => u.Expands (s.map f) (form e rhs) w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro _ _ _ _ m _ ih; exact .copy (into _ m) ih
  · intro _ _ _ _ _ m _ ih; exact .push (into _ m) ih
  · intro _ _ _ _ _ m _ ih; exact .pop (into _ m) ih
  · intro; exact .nil
  · intro _ _ _ _ _ ih; exact .terminal ih
  · intro _ _ _ _ _ _ _ ih₁ ih₂; exact .child ih₁ ih₂

private theorem sound
    (ei : ∀ x y, e x = e y → x = y) (fi : ∀ x y, f x = f y → x = y)
    (back : ∀ x r, r ∈ u.rules → head r = e x → ∃ q ∈ a.rules, lift e f q = r)
    {x s w} (d : u.Derives (e x) (s.map f) w) : a.Derives x s w := by
  suffices h : ∀ y t, e x = e y → s.map f = t.map f → a.Derives y t w from h x s rfl rfl
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => ∀ y t, x = e y → s = t.map f → a.Derives y t w)
    (motive_2 := fun s rhs w _ => ∀ t ts, s = t.map f → rhs = form e ts → a.Expands t ts w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · rintro _ _ _ _ mem _ ih y t rfl rfl
    obtain ⟨r,m,rh⟩ := back y _ mem rfl
    cases r <;> simp only [lift] at rh <;> try contradiction
    obtain ⟨eq,rfl⟩ := Rule.copy.inj rh
    obtain rfl := ei _ _ eq
    exact .copy m (ih _ _ rfl rfl)
  · rintro _ _ _ _ _ mem _ ih y t rfl rfl
    obtain ⟨r,m,rh⟩ := back y _ mem rfl
    cases r <;> simp only [lift] at rh <;> try contradiction
    obtain ⟨eq,rfl,rfl⟩ := Rule.push.inj rh
    obtain rfl := ei _ _ eq
    exact .push m (ih _ (_ :: t) rfl rfl)
  · rintro _ _ _ _ _ mem _ ih y t rfl et
    obtain ⟨r,m,rh⟩ := back y _ mem rfl
    cases r <;> simp only [lift] at rh <;> try contradiction
    obtain ⟨eq,rfl,rfl⟩ := Rule.pop.inj rh
    obtain rfl := ei _ _ eq
    cases t with
    | nil => contradiction
    | cons k t =>
      obtain ⟨eq,rfl⟩ := List.cons.inj et
      obtain rfl := fi _ _ eq
      exact .pop m (ih _ _ rfl rfl)
  · rintro _ t ts rfl eq
    cases ts <;> simp [form] at eq
    exact .nil
  · rintro _ _ _ _ _ ih t ts rfl eq
    rcases ts with _|⟨b|b,ts⟩ <;> simp [form,Sum.map] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .terminal (ih _ _ rfl rfl)
  · rintro _ _ _ _ _ _ _ ih₁ ih₂ t ts rfl eq
    rcases ts with _|⟨b|b,ts⟩ <;> simp [form,Sum.map] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .child (ih₁ _ _ rfl rfl) (ih₂ _ _ rfl rfl)

variable (b : Grammar M G T)

def left (x : N) : Option (N ⊕ M) := some (.inl x)
def right (y : M) : Option (N ⊕ M) := some (.inr y)

def grammar : Grammar (Option (N ⊕ M)) (F ⊕ G) T where
  start := none
  rules := .copy none [.inl (left a.start)] :: .copy none [.inl (right b.start)] ::
    (a.rules.map (lift left Sum.inl) ++ b.rules.map (lift right Sum.inr))

private theorem rule_cases {r} (m : r ∈ (grammar a b).rules) :
    r = .copy none [.inl (left a.start)] ∨ r = .copy none [.inl (right b.start)] ∨
    (∃ q ∈ a.rules, lift left Sum.inl q = r) ∨ (∃ q ∈ b.rules, lift right Sum.inr q = r) := by
  simpa only [grammar,List.mem_cons,List.mem_append,List.mem_map] using m

private theorem start_cases {r} (m : r ∈ (grammar a b).rules) (h : head r = none) :
    r = .copy none [.inl (left a.start)] ∨ r = .copy none [.inl (right b.start)] := by
  rcases rule_cases a b m with e|e|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · exact .inl e
  · exact .inr e
  · simp [left] at h
  · simp [right] at h

private theorem single {x s w} (d : u.Expands s [.inl x] w) : u.Derives x s w := by
  cases d with
  | child h t => cases t; simpa using h

theorem generates_iff (w : List T) :
    (grammar a b).Generates w ↔ a.Generates w ∨ b.Generates w := by
  constructor
  · intro d
    change (grammar a b).Derives none [] w at d
    cases d with
    | push m => rcases start_cases a b m rfl with e|e <;> contradiction
    | copy m sub =>
      rcases start_cases a b m rfl with e|e <;> cases e
      · left
        refine sound left Sum.inl a (grammar a b) ?_ ?_ ?_ (single _ sub)
        · simp [left]
        · simp
        · intro x r m hr
          rcases rule_cases a b m with rfl|rfl|h|⟨_,_,rfl⟩
          · contradiction
          · contradiction
          · exact h
          · simp [right,left] at hr
      · right
        refine sound right Sum.inr b (grammar a b) ?_ ?_ ?_ (single _ sub)
        · simp [right]
        · simp
        · intro x r m hr
          rcases rule_cases a b m with rfl|rfl|⟨_,_,rfl⟩|h
          · contradiction
          · contradiction
          · simp [right,left] at hr
          · exact h
  · have wrap {x} (m : Rule.copy none [.inl x] ∈ (grammar a b).rules)
        (d : (grammar a b).Derives x [] w) : (grammar a b).Generates w := by
      rw [← List.append_nil w]
      exact .copy m (.child d .nil)
    rintro (d|d)
    · apply wrap List.mem_cons_self
      exact complete left Sum.inl a _ (fun r hr => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr)))) d
    · apply wrap (List.mem_cons_of_mem _ List.mem_cons_self)
      exact complete right Sum.inr b _ (fun r hr => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr)))) d

end Union

variable {T : Type} {L M : Lang T}

theorem Indexed.union (a : Indexed L) (b : Indexed M) : Indexed (fun w => L w ∨ M w) := by
  obtain ⟨_,_,g,hg⟩ := a
  obtain ⟨_,_,h,hh⟩ := b
  exact ⟨_,_,Union.grammar g h, fun w => by rw [Union.generates_iff,hg,hh]⟩

theorem FiniteMeet.union (a : FiniteMeet L) (b : FiniteMeet M) :
    FiniteMeet (fun w => L w ∨ M w) := by
  obtain ⟨xs,hx,ex⟩ := a
  obtain ⟨ys,hy,ey⟩ := b
  refine ⟨xs.flatMap (fun p => ys.map (fun q w => p w ∨ q w)),?_,?_⟩
  · intro r h
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (hx p hp).union (hy q hq)
  · intro w
    constructor
    · rintro h r hr
      obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact h.elim (fun l => .inl ((ex w).mp l p hp)) (fun m => .inr ((ey w).mp m q hq))
    · intro h
      by_cases l : L w
      · exact .inl l
      · right
        apply (ey w).mpr
        intro q hq
        apply Classical.byContradiction; intro bad
        apply l
        apply (ex w).mpr
        intro p hp
        have test := h _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
        exact test.resolve_right bad

end CM.IG
