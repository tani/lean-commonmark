import CM.Surface.SmithProfile

/-!
# Pumping matched branches without constructing a grounded grammar

Two nested, balanced path segments have a pair of contexts between
them. Their combined weight counts marked siblings along both arms.
A repeated entry state, exit state and stack profile permit iterating
both arms simultaneously. After fixing the outermost five iterations,
at least two marks lie in a single fixed contiguous side word. Further
iterations can add arbitrarily many marks without changing that word.
-/
namespace CM.IG.Smith
variable {N F T : Type} (g : Grammar N F T) (m : T → Bool)
variable {s t z : List F} {x y u v a b : Option N} {i j : Nat} {f : F}

private theorem context_trans {l r l' r' : List T}
    (c : Context g x s u t l r) (d : Context g u t a z l' r') :
    Context g x s a z (l ++ l') (r' ++ r) := by
  intro w h
  simpa only [List.append_assoc] using c _ (d _ h)

private theorem context_nil : Context g x s x s [] [] := by
  intro w h
  simpa

def Arms (s : List F) (x y : Option N) (t : List F) (u v : Option N) (i : Nat) : Prop :=
  ∃ l r p q, i ≤ mass m l + mass m r + mass m p + mass m q ∧
    Context g x s u t l r ∧ Context g v t y s p q

structure Wrap (s : List F) (x y : Option N) (t : List F) (u v : Option N) (i : Nat) : Prop where
  actual : Arms g m s x y t u v i
  rebase : ∀ s', profile g m s' = profile g m s →
    ∃ t', profile g m t' = profile g m t ∧ Arms g m s' x y t' u v i

private theorem arms_trans (h : Arms g m s x y t u v i) (e : Arms g m t u v z a b j) :
    Arms g m s x y z a b (i+j) := by
  obtain ⟨l,r,p,q,w,h₁,h₂⟩ := h
  obtain ⟨l',r',p',q',w',e₁,e₂⟩ := e
  refine ⟨_,_,_,_,?_,context_trans g h₁ e₁,context_trans g e₂ h₂⟩
  simp only [mass_append]
  omega

theorem wrap_trans (h : Wrap g m s x y t u v i) (e : Wrap g m t u v z a b j) :
    Wrap g m s x y z a b (i+j) := by
  refine ⟨arms_trans g m h.actual e.actual,?_⟩
  intro s' hs
  obtain ⟨t',ht,c⟩ := h.rebase s' hs
  obtain ⟨z',hz,d⟩ := e.rebase t' ht
  exact ⟨_,hz,arms_trans g m c d⟩

theorem wrap_nil : Wrap g m s x y s x y 0 := by
  have nil (s : List F) : Arms g m s x y s x y 0 :=
    ⟨[],[],[],[],Nat.zero_le _,context_nil g,context_nil g⟩
  exact ⟨nil s,fun t ht => ⟨t,ht,nil t⟩⟩

theorem wrap_valid (h : Wrap g m s x y t u v i)
    (rx : Reach g x s) (py : Productive g y s) :
    Reach g u t ∧ Productive g v t := by
  obtain ⟨l,r,p,q,_,left,right⟩ := h.actual
  obtain ⟨_,_,hx⟩ := rx
  obtain ⟨_,hy⟩ := py
  exact ⟨⟨_,_,context_trans g hx left⟩,⟨_,right _ hy⟩⟩

theorem wrap_lift {b : Nat} (push : ∀ t, Context g x t u (f::t) [] [])
    (pop : Pop g m s f v y b) : Wrap g m s x y (f::s) u v b := by
  have arms (t) (ht : profile g m t = profile g m s) :
      Arms g m t x y (f::t) u v b := by
    obtain ⟨p,q,w,c⟩ := pop t ht
    exact ⟨[],[],p,q,by simpa using w,push t,c⟩
  exact ⟨arms s rfl,fun t ht => ⟨_,profile_cons g m ht f,arms t ht⟩⟩

theorem loop_edge (h : Loop g m s x y i) : Edge g m s x y i := by
  induction h with
  | nil => exact fun _ _ => ⟨[],[],Nat.zero_le _,context_nil g⟩
  | flat h _ => exact h
  | trans _ _ left right =>
    intro t ht
    obtain ⟨l,r,w,c⟩ := left t ht
    obtain ⟨l',r',w',c'⟩ := right t ht
    refine ⟨_,_,?_,context_trans g c c'⟩
    simp only [mass_append]
    omega
  | @lift s x y f u v i b push _ pop _ inner =>
    intro t ht
    obtain ⟨l,r,w,c⟩ := inner _ (profile_cons g m ht f)
    obtain ⟨p,q,w',c'⟩ := pop t ht
    refine ⟨_,_,?_,context_trans g (push t) (context_trans g c c')⟩
    simp only [mass_append,mass_nil]
    omega

theorem loop_prod (h : Loop g m s x y i) (py : Productive g y s) : Productive g x s := by
  obtain ⟨_,_,_,c⟩ := loop_edge g m h s rfl
  obtain ⟨_,hy⟩ := py
  exact ⟨_, c _ hy⟩

theorem wrap_left {z : Option N} (h : Loop g m s y z j) : Wrap g m s x z s x y j := by
  have arms (t) (ht : profile g m t = profile g m s) :
      Arms g m t x z t x y j := by
    obtain ⟨p,q,w,c⟩ := loop_edge g m h t ht
    exact ⟨[],[],p,q,by simpa using w,context_nil g,c⟩
  exact ⟨arms s rfl,fun t ht => ⟨_,ht,arms t ht⟩⟩

theorem wrap_right {z : Option N} (h : Loop g m s x y i) : Wrap g m s x z s y z i := by
  have arms (t) (ht : profile g m t = profile g m s) :
      Arms g m t x z t y z i := by
    obtain ⟨l,r,w,c⟩ := loop_edge g m h t ht
    exact ⟨l,r,[],[],by simpa using w,c,context_nil g⟩
  exact ⟨arms s rfl,fun t ht => ⟨_,ht,arms t ht⟩⟩


/-- Rebase the same two arms under an arbitrary previously inserted copy.
Each copy contributes at least one mark. -/
private theorem repeat_arms (h : Wrap g m s x y t x y i)
    (hi : 0 < i) (ht : profile g m t = profile g m s)
    (z : List F) (hz : profile g m z = profile g m s) (n : Nat) :
    ∃ d, profile g m d = profile g m s ∧ Arms g m z x y d x y n := by
  induction n with
  | zero => exact ⟨_,hz,(wrap_nil g m).actual⟩
  | succ n ih =>
    obtain ⟨d,hd,arms⟩ := ih
    obtain ⟨e,he,extra⟩ := h.rebase d hd
    obtain ⟨l,r,p,q,bound,left,right⟩ := arms_trans g m arms extra
    exact ⟨e,he.trans ht,l,r,p,q,by omega,left,right⟩

/-- Close the innermost copy by using the original path segment. -/
private theorem large_context (h : Wrap g m s x y t x y i)
    (hi : 0 < i) (ht : profile g m t = profile g m s)
    (core : Loop g m t x y j) (z : List F) (hz : profile g m z = profile g m s)
    (n : Nat) :
    ∃ l r, n ≤ mass m l + mass m r ∧ Context g x z y z l r := by
  obtain ⟨d,hd,l,r,p,q,bound,left,right⟩ := repeat_arms g m h hi ht z hz n
  obtain ⟨l',r',_,center⟩ := loop_edge g m core d (hd.trans ht.symm)
  refine ⟨_,_,?_,context_trans g left (context_trans g center right)⟩
  simp only [mass_append]
  omega

/-- Five side marks distributed over four consecutive factors give a
fixed close pair, independently of the sizes of the variable contexts. -/
private theorem short_factor {l r p q a b c u v : List T}
    (bound : 5 ≤ mass m l + mass m r + mass m p + mass m q)
    (ap : Apart m (l.length + r.length + p.length + q.length + 1)
      (a ++ (l ++ (u ++ (p ++ c ++ q) ++ v) ++ r) ++ b)) :
    False := by
  have hl : mass m l < 2 := by
    apply Classical.byContradiction; intro h
    have := ap a l (u ++ p ++ c ++ q ++ v ++ r ++ b)
      (by simp only [List.append_assoc]) (by omega)
    omega
  have hr : mass m r < 2 := by
    apply Classical.byContradiction; intro h
    have := ap (a ++ l ++ u ++ p ++ c ++ q ++ v) r b
      (by simp only [List.append_assoc]) (by omega)
    omega
  have hp : mass m p < 2 := by
    apply Classical.byContradiction; intro h
    have := ap (a ++ l ++ u) p (c ++ q ++ v ++ r ++ b)
      (by simp only [List.append_assoc]) (by omega)
    omega
  have := ap (a ++ l ++ u ++ p ++ c) q (v ++ r ++ b)
      (by simp only [List.append_assoc]) (by omega)
  omega

/-- A productive repeated label in a rare language has zero weight
between its two occurrences. No pumping lemma is assumed. -/
theorem pump (rare : Rare m g.Generates) (h : Wrap g m s x y t u v i)
    (rx : Reach g x s) (py : Productive g y s) (loop : Loop g m t u v j)
    (e : label g m s x y = label g m t u v) : i = 0 := by
  simp only [label,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,e⟩ := e
  apply Classical.byContradiction; intro ne
  have hi : 0 < i := Nat.pos_of_ne_zero ne
  obtain ⟨z,hz,l,r,p,q,bound,left,right⟩ := repeat_arms g m h hi e.symm s rfl 5
  obtain ⟨k,hk⟩ := rare (l.length + r.length + p.length + q.length + 1)
  obtain ⟨u,v,large,center⟩ := large_context g m h hi e.symm loop z hz k
  obtain ⟨a,b,out⟩ := rx
  obtain ⟨c,hy⟩ := py
  have w := out _ (left _ (center _ (right _ hy)))
  apply short_factor m (a := a) (b := b) (c := c) (u := u) (v := v) bound
  apply hk _ w
  simp only [mass_append]
  omega

end CM.IG.Smith
