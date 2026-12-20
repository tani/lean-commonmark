import CM.Indexed

/-!
# Regular lookahead at arbitrary indexed productions

The lookahead machine reads from right to left, beginning at the end of the
whole document. A rule tests the entire suffix at its starting point, even
when the rule itself yields ε. The semantics passes *actual strings* to the
children. No information about the caller's index stack is hidden there.

The construction uses two boundary states per nonterminal. The old stack
alphabet, copy operation, push and pop are unchanged. Only the compiler
enumerates finite states, so this is also an existence proof for very large
finite lookahead machines. No disjointness of the guards is required.
-/
namespace CM.IG.Look

structure DFA (Q T : Type) where
  states : List Q
  all : ∀ q, q ∈ states
  step : T → Q → Q
  eof : Q

variable {N F T Q : Type}

def DFA.run (m : DFA Q T) (w : List T) : Q := w.foldr m.step m.eof

@[simp] theorem DFA.run_cons (m : DFA Q T) (a : T) (w : List T) :
    m.run (a :: w) = m.step a (m.run w) := rfl

abbrev Guard (N F T Q : Type) := Rule N F T → Q → Bool
abbrev Tag (N Q : Type) := Option (N × Q × Q)

variable (g : Grammar N F T) (m : DFA Q T) (allow : Guard N F T Q)

mutual
  /-- Derives x s w z says x with stack s yields w in right context z. -/
  inductive Derives : N → List F → List T → List T → Prop where
    | copy {x rhs s w z} (mem : .copy x rhs ∈ g.rules)
        (ok : allow (.copy x rhs) (m.run (w ++ z)) = true)
        (children : Expands s rhs w z) : Derives x s w z
    | push {x y f s w z} (mem : .push x y f ∈ g.rules)
        (ok : allow (.push x y f) (m.run (w ++ z)) = true)
        (child : Derives y (f :: s) w z) : Derives x s w z
    | pop {x f rhs s w z} (mem : .pop x f rhs ∈ g.rules)
        (ok : allow (.pop x f rhs) (m.run (w ++ z)) = true)
        (children : Expands s rhs w z) : Derives x (f :: s) w z

  inductive Expands : List F → Form N T → List T → List T → Prop where
    | nil {s z} : Expands s [] [] z
    | terminal {t rhs s w z} (rest : Expands s rhs w z) :
        Expands s (.inr t :: rhs) (t :: w) z
    | child {x rhs s u w z} (child : Derives x s u (w ++ z))
        (rest : Expands s rhs w z) : Expands s (.inl x :: rhs) (u ++ w) z
end

def Generates (w : List T) : Prop := Derives g m allow g.start [] w []

/-- All decorations of a form compatible with the known right boundary.
The resulting state is the left boundary. -/
def paths (q : Q) : Form N T → List (Q × Form (Tag N Q) T)
  | [] => [(q,[])]
  | .inr t :: rhs => (paths q rhs).map fun (r,v) => (m.step t r,.inr t :: v)
  | .inl x :: rhs => (paths q rhs).flatMap fun (r,v) =>
      m.states.map fun p => (p,.inl (some (x,p,r)) :: v)

/-- Expand a rule over the two boundary states. The predicate is applied
to the left boundary only, before the generated rule enters the table. -/
def decorate (r : Rule N F T) (q : Q) : List (Rule (Tag N Q) F T) :=
  match r with
  | .copy x rhs => (paths m q rhs).flatMap fun (p,v) =>
      if allow r p then [.copy (some (x,p,q)) v] else []
  | .push x y f => m.states.flatMap fun p =>
      if allow r p then [.push (some (x,p,q)) (some (y,p,q)) f] else []
  | .pop x f rhs => (paths m q rhs).flatMap fun (p,v) =>
      if allow r p then [.pop (some (x,p,q)) f v] else []

variable (accept : Q → Bool)

/-- A whole-stream test can be imposed at the fresh root. -/
def restrict : Grammar (Tag N Q) F T where
  start := none
  rules := ((m.states.filter accept).map fun p => .copy none [.inl (some (g.start,p,m.eof))]) ++
    g.rules.flatMap fun r => m.states.flatMap (decorate m allow r)

private theorem includeRule {r : Rule N F T} {q : Q} {s}
    (mem : r ∈ g.rules) (d : s ∈ decorate m allow r q) :
    s ∈ (restrict g m allow accept).rules :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨r,mem,List.mem_flatMap.mpr ⟨q,m.all q,d⟩⟩)

theorem annotateTo {x s w z} (d : Derives g m allow x s w z) :
    (restrict g m allow accept).Derives (some (x,m.run (w ++ z),m.run z)) s w := by
  refine Derives.rec
    (motive_1 := fun x s w z _ =>
      (restrict g m allow accept).Derives (some (x,m.run (w ++ z),m.run z)) s w)
    (motive_2 := fun s rhs w z _ => ∃ v, (m.run (w ++ z),v) ∈ paths m (m.run z) rhs ∧
      (restrict g m allow accept).Expands s v w) ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s w z mem ok _ ih
    obtain ⟨v,path,hv⟩ := ih
    refine .copy (includeRule g m allow accept (q := m.run z) mem ?_) hv
    rw [decorate]
    exact List.mem_flatMap.mpr ⟨_,path,by simp [ok]⟩
  · intro x y f s w z mem ok _ ih
    refine .push (includeRule g m allow accept (q := m.run z) mem ?_) ih
    rw [decorate]
    exact List.mem_flatMap.mpr ⟨_,m.all (m.run (w ++ z)),by simp [ok]⟩
  · intro x f rhs s w z mem ok _ ih
    obtain ⟨v,path,hv⟩ := ih
    refine .pop (includeRule g m allow accept (q := m.run z) mem ?_) hv
    rw [decorate]
    exact List.mem_flatMap.mpr ⟨_,path,by simp [ok]⟩
  · intro s z
    exact ⟨[],List.mem_cons_self,.nil⟩
  · intro t rhs s w z _ ih
    obtain ⟨v,path,hv⟩ := ih
    refine ⟨_,?_,.terminal hv⟩
    rw [paths]
    exact List.mem_map.mpr ⟨_,path,rfl⟩
  · intro x rhs s u w z _ _ ih₁ ih₂
    obtain ⟨v,path,hv⟩ := ih₂
    refine ⟨_,?_,.child ih₁ hv⟩
    rw [paths,List.append_assoc]
    exact List.mem_flatMap.mpr ⟨_,path,List.mem_map.mpr ⟨_,m.all _,rfl⟩⟩

private def Recover (tag : Tag N Q) (s : List F) (w : List T) : Prop :=
  match tag with
  | none => Derives g m allow g.start s w [] ∧ accept (m.run w) = true
  | some (x,p,q) => ∀ z, q = m.run z → p = m.run (w ++ z) ∧ Derives g m allow x s w z

private theorem recover {tag s w} (d : (restrict g m allow accept).Derives tag s w) :
    Recover g m allow accept tag s w := by
  refine Grammar.Derives.rec
    (motive_1 := fun tag s w _ => Recover g m allow accept tag s w)
    (motive_2 := fun s v w _ => ∀ p q rhs, (p,v) ∈ paths m q rhs →
      ∀ z, q = m.run z → p = m.run (w ++ z) ∧ Expands g m allow s rhs w z)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro tag v s w hm _ ih
    rcases List.mem_append.mp hm with root | rest
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp root
      have allowed := (List.mem_filter.mp hp).2
      cases eq
      have path : (p,[Sum.inl (some (g.start,p,m.eof))]) ∈
          paths m m.eof [.inl g.start] := by
        rw [paths]
        exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨_,m.all _,rfl⟩⟩
      obtain ⟨ep,e⟩ := ih _ _ _ path [] rfl
      cases e with
      | child hd ht =>
        cases ht
        simp only [List.append_nil,List.nil_append] at *
        exact ⟨hd,ep ▸ allowed⟩
    · obtain ⟨r,mem,more⟩ := List.mem_flatMap.mp rest
      obtain ⟨q,_,h⟩ := List.mem_flatMap.mp more
      cases r with
      | copy x rhs =>
        rw [decorate] at h
        obtain ⟨⟨p,v'⟩,path,h⟩ := List.mem_flatMap.mp h
        simp only at h
        split at h
        · rename_i ok
          have hv := List.mem_singleton.mp h
          cases hv
          intro z eq
          obtain ⟨ep,t⟩ := ih _ _ _ path z eq
          exact ⟨ep,.copy mem (ep ▸ ok) t⟩
        · contradiction
      | push x y f =>
        rw [decorate] at h
        obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
        split at h <;> simp at h
      | pop x f rhs =>
        rw [decorate] at h
        obtain ⟨⟨p,v'⟩,_,h⟩ := List.mem_flatMap.mp h
        simp only at h
        split at h <;> simp at h
  · intro tag tag' f s w mem _ ih
    rcases List.mem_append.mp mem with root | rest
    · simp at root
    obtain ⟨r,mem,more⟩ := List.mem_flatMap.mp rest
    obtain ⟨q,_,h⟩ := List.mem_flatMap.mp more
    cases r with
    | push x y f' =>
      rw [decorate] at h
      obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i ok
        have eq := List.mem_singleton.mp h
        cases eq
        intro z eq
        obtain ⟨ep,t⟩ := ih z eq
        exact ⟨ep,.push mem (ep ▸ ok) t⟩
      · contradiction
    | copy x rhs | pop x f rhs =>
      rw [decorate] at h
      obtain ⟨⟨p,v'⟩,_,h⟩ := List.mem_flatMap.mp h
      simp only at h
      split at h <;> simp at h
  · intro tag f v s w mem _ ih
    rcases List.mem_append.mp mem with root | rest
    · simp at root
    obtain ⟨r,mem,more⟩ := List.mem_flatMap.mp rest
    obtain ⟨q,_,h⟩ := List.mem_flatMap.mp more
    cases r with
    | pop x f' rhs =>
      rw [decorate] at h
      obtain ⟨⟨p,v'⟩,path,h⟩ := List.mem_flatMap.mp h
      simp only at h
      split at h
      · rename_i ok
        have eq := List.mem_singleton.mp h
        cases eq
        intro z eq
        obtain ⟨ep,t⟩ := ih _ _ _ path z eq
        exact ⟨ep,.pop mem (ep ▸ ok) t⟩
      · contradiction
    | push x y f =>
      rw [decorate] at h
      obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
      split at h <;> simp at h
    | copy x rhs =>
      rw [decorate] at h
      obtain ⟨⟨p,v'⟩,_,h⟩ := List.mem_flatMap.mp h
      simp only at h
      split at h <;> simp at h
  · intro s p q rhs path z eq
    match rhs with
    | [] =>
      simp [paths] at path
      exact ⟨path.trans eq,.nil⟩
    | .inr _ :: _ | .inl _ :: _ => simp [paths] at path
  · intro a v s w _ ih p q rhs path z eq
    match rhs with
    | [] | .inl _ :: _ => simp [paths] at path
    | .inr t :: zs =>
      rw [paths] at path
      obtain ⟨⟨r,v'⟩,path,eq'⟩ := List.mem_map.mp path
      cases eq'
      obtain ⟨ep,rest⟩ := ih _ _ _ path z eq
      exact ⟨congrArg (m.step _) ep,.terminal rest⟩
  · intro tag v s u w _ _ ih₁ ih₂ p q rhs path z eq
    match rhs with
    | [] | .inr _ :: _ => simp [paths] at path
    | .inl x :: zs =>
      rw [paths] at path
      obtain ⟨⟨r,v'⟩,path,h⟩ := List.mem_flatMap.mp path
      obtain ⟨p',_,eq'⟩ := List.mem_map.mp h
      cases eq'
      obtain ⟨er,rest⟩ := ih₂ _ _ _ path z eq
      obtain ⟨ep,first⟩ := ih₁ _ er
      exact ⟨by rw [List.append_assoc]; exact ep,.child first rest⟩

theorem restrict_iff (w : List T) :
    (restrict g m allow accept).Generates w ↔
      Generates g m allow w ∧ accept (m.run w) = true := by
  constructor
  · exact fun d => recover g m allow accept d
  · rintro ⟨d,h⟩
    have hd := annotateTo g m allow accept d
    change (restrict g m allow accept).Derives none [] w
    refine .copy (List.mem_append_left _ (List.mem_map.mpr
      ⟨m.run (w ++ []),List.mem_filter.mpr ⟨m.all _,by simpa using h⟩,rfl⟩)) ?_
    simpa using Grammar.Expands.child hd (.nil (s := []))

def compile : Grammar (Tag N Q) F T := restrict g m allow (fun _ => true)

theorem compile_iff (w : List T) :
    (compile g m allow).Generates w ↔ Generates g m allow w := by
  simp [compile,restrict_iff]

/-- Every guarded derivation erases to a derivation of the original
grammar. The converse holds when all rule guards are true. -/
theorem erase {x s w z} (d : Derives g m allow x s w z) : g.Derives x s w := by
  refine Derives.rec
    (motive_1 := fun x s w _ _ => g.Derives x s w)
    (motive_2 := fun s rhs w _ _ => g.Expands s rhs w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · exact @fun _ _ _ _ _ h _ _ ih => .copy h ih
  · exact @fun _ _ _ _ _ _ h _ _ ih => .push h ih
  · exact @fun _ _ _ _ _ _ h _ _ ih => .pop h ih
  · exact @fun _ _ => .nil
  · exact @fun _ _ _ _ _ _ ih => .terminal ih
  · exact @fun _ _ _ _ _ _ _ _ ih₁ ih₂ => .child ih₁ ih₂

theorem unguarded_iff (w : List T) :
    Generates g m (fun _ _ => true) w ↔ g.Generates w := by
  constructor
  · exact fun d => erase g m _ d
  · intro d
    suffices ∀ z, Derives g m (fun _ _ => true) g.start [] w z from this []
    refine Grammar.Derives.rec
      (motive_1 := fun x s v _ => ∀ z, Derives g m (fun _ _ => true) x s v z)
      (motive_2 := fun s rhs v _ => ∀ z, Expands g m (fun _ _ => true) s rhs v z)
      ?_ ?_ ?_ ?_ ?_ ?_ d
    · exact @fun _ _ _ _ h _ ih _ => .copy h rfl (ih _)
    · exact @fun _ _ _ _ _ h _ ih _ => .push h rfl (ih _)
    · exact @fun _ _ _ _ _ h _ ih _ => .pop h rfl (ih _)
    · exact @fun _ _ => .nil
    · exact @fun _ _ _ _ _ ih _ => .terminal (ih _)
    · exact @fun _ _ _ _ _ _ _ ih₁ ih₂ _ => .child (ih₁ _) (ih₂ _)

def intersect : Grammar (Tag N Q) F T := restrict g m (fun _ _ => true) accept

theorem intersect_iff (w : List T) :
    (intersect g m accept).Generates w ↔ g.Generates w ∧ accept (m.run w) = true := by
  rw [intersect,restrict_iff,unguarded_iff]

end CM.IG.Look
