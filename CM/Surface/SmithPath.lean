import CM.Surface.SmithCore

/-!
# From a marked derivation to a balanced path

A nonterminal with a marked leaf follows a child of at least average
marked mass (a terminal counts as a child). Each branching point with
marked siblings contributes one to the weight. A common upper bound on
rule widths bounds the ratio of parent mass to selected child mass.
-/
namespace CM.IG.Smith
variable {N F T : Type} (g : Grammar N F T) (m : T → Bool)

private def width : Rule N F T → Nat
  | .copy _ rhs | .pop _ _ rhs => rhs.length
  | .push .. => 1

def arity : Nat := (g.rules.map width).sum + 1
theorem arity_pos : 0 < arity g := Nat.succ_pos _

private theorem width_le {r : Rule N F T} (h : r ∈ g.rules) : width r ≤ arity g := by
  obtain ⟨u,v,e⟩ := List.append_of_mem h
  rw [arity,e,List.map_append,List.map_cons]
  clear e
  induction u with
  | nil => simp only [List.map_nil,List.nil_append,List.sum_cons]; omega
  | cons a u ih =>
    simp only [List.map_cons,List.cons_append,List.sum_cons]
    omega

/-- A path starting above stack bottom factors at the first exit
from its current level. -/
private def Done : List F → Option N → Nat → Prop
  | [], x, k => Loop g m [] x none k
  | f :: s, x, k =>
    ∃ y z i b j, Loop g m (f :: s) x y i ∧ Pop g m s f y z b ∧ b ≤ 1 ∧
      Done s z j ∧ k = i + b + j

private theorem Done.finish (s : List F) : Done g m s none 0 := by
  induction s with
  | nil => exact Loop.nil
  | cons f s ih =>
    rw [Done]
    refine ⟨none, none, 0, 0, 0, .nil, ?_, Nat.zero_le _, ih, rfl⟩
    intro t _
    exact ⟨[], [], Nat.zero_le _, fun w h => by simpa using h⟩

private theorem Done.prepend {s : List F} {x y : Option N} {i j : Nat}
    (p : Loop g m s x y i) (h : Done g m s y j) : Done g m s x (i+j) := by
  cases s with
  | nil => exact Loop.trans p h
  | cons f s =>
    rw [Done] at h ⊢
    obtain ⟨a,c,k,b,l,q,exit,one,r,rfl⟩ := h
    exact ⟨a,c,i+k,b,l,.trans p q,exit,one,r,by omega⟩

private theorem Done.enter {s : List F} {x y : Option N} {f : F} {k : Nat}
    (p : ∀ t, Context g x t y (f::t) [] []) (h : Done g m (f::s) y k) : Done g m s x k := by
  rw [Done] at h
  obtain ⟨a,c,i,b,j,h,exit,one,r,rfl⟩ := h
  exact Done.prepend g m (.lift p h exit one) r

private theorem Done.exit {s : List F} {x y : Option N} {f : F} {b k : Nat}
    (p : Pop g m s f x y b) (one : b ≤ 1) (h : Done g m s y k) : Done g m (f::s) x (b+k) := by
  rw [Done]
  exact ⟨x,y,0,b,k,.nil,p,one,h,by omega⟩

/-- Siblings can be replayed at any stack of the same profile,
preserving a positive number of marks whenever the original had any. -/
private def Side (s : List F) (rhs : Form N T) (a : Nat) : Prop :=
  ∀ t, profile g m t = profile g m s →
    ∃ v, g.Expands t rhs v ∧ (0 < a → 0 < mass m v)

private theorem replay {x : N} {s t : List F} {v : List T}
    (h : g.Derives x s v) (e : profile g m t = profile g m s) :
    ∃ w, g.Derives x t w ∧ (0 < mass m v → 0 < mass m w) := by
  have a : profile g m t x (decide (0 < mass m v)) := by
    rw [e]
    exact ⟨v,h,fun h => of_decide_eq_true h⟩
  obtain ⟨w,d,ok⟩ := a
  exact ⟨w,d,fun h => ok (decide_eq_true h)⟩

/-- Focus on a single productive child, with all other children
compiled into its surrounding context. -/
private def Focus (s : List F) (rhs : Form N T) (a : Nat) : Prop :=
  ∃ y k b n, Done g m s y k ∧ b ≤ 1 ∧ n ≤ arity g ^ k ∧
    a ≤ rhs.length * n ∧ (b = 0 → a ≤ n) ∧
    ∀ t, profile g m t = profile g m s →
      ∃ l r, b ≤ mass m l + mass m r ∧
        ∀ w, D g y t w → g.Expands t rhs (l ++ w ++ r)

private def Choices (s : List F) (rhs : Form N T) (a : Nat) : Prop :=
  Side g m s rhs a ∧ (0 < a → Focus g m s rhs a)

private theorem base (s : List F) : Choices g m s [] 0 :=
  ⟨fun _ _ => ⟨[], .nil, id⟩, fun h => False.elim (Nat.lt_irrefl _ h)⟩

private theorem mass_char (c : T) : mass m [c] ≤ 1 := by
  unfold mass
  cases h : m c <;> simp [h]

private theorem literal (s : List F) (c : T) : Choices g m s [.inr c] (mass m [c]) := by
  refine ⟨fun _ _ => ⟨[c], .terminal .nil, id⟩,fun _ =>
    ⟨none,0,0,1,Done.finish _ _ _,by decide,by simp, mass_char m c,fun _ => mass_char m c,?_⟩⟩
  intro t _
  refine ⟨[c],[],Nat.zero_le _,?_⟩
  intro w hw
  change w = [] at hw
  subst w
  exact .terminal .nil

private def Branch (s : List F) (x : N) (w : List T) : Prop :=
  0 < mass m w → ∃ k, Done g m s (some x) k ∧ mass m w ≤ arity g ^ k

private theorem child {x : N} {s : List F} {w : List T}
    (d : g.Derives x s w) (h : Branch g m s x w) :
    Choices g m s [.inl x] (mass m w) := by
  constructor
  · intro t e
    obtain ⟨u,hu,positive⟩ := replay g m d e
    exact ⟨u,by simpa only [List.append_nil] using
      Grammar.Expands.child (rhs := []) hu .nil,positive⟩
  · intro p
    obtain ⟨k,hk,bound⟩ := h p
    refine ⟨some x,k,0,mass m w,hk,by decide,bound,by simp,fun _ => Nat.le_refl _,?_⟩
    intro t _
    refine ⟨[],[],Nat.zero_le _,?_⟩
    intro w hw
    exact .child hw .nil

private theorem cons_expands {t : List F} {c : N ⊕ T} {rhs} {u v : List T}
    (h : g.Expands t [c] u) (rest : g.Expands t rhs v) :
    g.Expands t (c :: rhs) (u ++ v) := by
  cases h with
  | terminal done => cases done; exact .terminal rest
  | child d done => cases done; rw [List.append_nil]; exact .child d rest

private theorem choose_head {s : List F} {c : N ⊕ T} {rhs : Form N T} {a b : Nat}
    (h : Focus g m s [c] a) (tail : Side g m s rhs b) (ble : b ≤ rhs.length * a) :
    Focus g m s (c :: rhs) (a+b) := by
  obtain ⟨y,k,i,n,d,one,pow,le,zero,f⟩ := h
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at le
  refine ⟨y,k,if b = 0 then i else 1,n,d,by split <;> omega,pow,?_,?_,?_⟩
  · rw [List.length_cons,Nat.succ_mul]
    have := Nat.mul_le_mul_left rhs.length le
    omega
  · split <;> intro h <;> omega
  · intro t e
    obtain ⟨l,r,bound,ctx⟩ := f t e
    obtain ⟨v,hv,positive⟩ := tail t e
    refine ⟨l,r++v,?_,?_⟩
    · rw [mass_append]; split <;> omega
    · intro w hw
      rw [← List.append_assoc]
      exact cons_expands g (ctx w hw) hv

private theorem choose_tail {s : List F} {c : N ⊕ T} {rhs : Form N T} {a b : Nat}
    (head : Side g m s [c] a) (h : Focus g m s rhs b)
    (strict : rhs.length * a < b) :
    Focus g m s (c :: rhs) (a+b) := by
  obtain ⟨y,k,i,n,d,one,pow,le,zero,f⟩ := h
  have small : a ≤ n := by
    by_cases an : a ≤ n
    · exact an
    · have := Nat.mul_le_mul_left rhs.length (Nat.le_of_not_le an)
      omega
  refine ⟨y,k,if a = 0 then i else 1,n,d,by split <;> omega,pow,?_,?_,?_⟩
  · rw [List.length_cons,Nat.succ_mul]; omega
  · split <;> intro h <;> omega
  · intro t e
    obtain ⟨l,r,bound,ctx⟩ := f t e
    obtain ⟨u,hu,positive⟩ := head t e
    refine ⟨u++l,r,?_,?_⟩
    · rw [mass_append]; split <;> omega
    · intro w hw
      simpa only [List.append_assoc] using cons_expands g hu (ctx w hw)

private theorem cons {s : List F} {c : N ⊕ T} {rhs : Form N T} {a b : Nat}
    (x : Choices g m s [c] a) (y : Choices g m s rhs b) :
    Choices g m s (c :: rhs) (a+b) := by
  constructor
  · intro t e
    obtain ⟨u,hu,pu⟩ := x.1 t e
    obtain ⟨v,hv,pv⟩ := y.1 t e
    exact ⟨u++v,cons_expands g hu hv,by rw [mass_append]; omega⟩
  · intro p
    by_cases h : b ≤ rhs.length * a
    · have ha : 0 < a := by
        by_cases az : a = 0
        · rw [az,Nat.mul_zero] at h; omega
        · omega
      exact choose_head g m (x.2 ha) y.1 h
    · have pb : 0 < b := by omega
      exact choose_tail g m x.1 (y.2 pb) (by omega)

private theorem focus_bound {rhs : Form N T} {a n b k : Nat}
    (hr : rhs.length ≤ arity g) (one : b ≤ 1) (pow : n ≤ arity g ^ k)
    (bound : a ≤ rhs.length * n) (zero : b = 0 → a ≤ n) :
    a ≤ arity g ^ (b+k) := by
  rcases Nat.eq_zero_or_pos b with h|h
  · rw [h,Nat.zero_add]
    exact Nat.le_trans (zero h) pow
  · rw [show b+k = k+1 from by omega,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans bound (Nat.mul_le_mul hr pow)

private theorem descend {x : N} {s : List F} {w : List T} (h : g.Derives x s w) :
    Branch g m s x w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => Branch g m s x w)
    (motive_2 := fun s rhs w _ => Choices g m s rhs (mass m w))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s w mem _ ih positive
    obtain ⟨y,k,b,n,d,one,pow,le,zero,f⟩ := ih.2 positive
    have e : Edge g m s (some x) y b := by
      intro t eq
      obtain ⟨l,r,p,h⟩ := f t eq
      exact ⟨l,r,p,fun u hu => Grammar.Derives.copy mem (h u hu)⟩
    exact ⟨b+k,Done.prepend g m (.flat e one) d,
      focus_bound g (rhs := rhs) (width_le g mem) one pow le zero⟩
  · intro x y f s w mem _ ih positive
    obtain ⟨k,d,bound⟩ := ih positive
    refine ⟨k,Done.enter g m ?_ d,bound⟩
    intro t v hv
    simp only [List.nil_append,List.append_nil]
    exact Grammar.Derives.push mem hv
  · intro x f rhs s w mem _ ih positive
    obtain ⟨y,k,b,n,d,one,pow,le,zero,h⟩ := ih.2 positive
    have p : Pop g m s f (some x) y b := by
      intro t eq
      obtain ⟨l,r,p,h⟩ := h t eq
      exact ⟨l,r,p,fun u hu => Grammar.Derives.pop mem (h u hu)⟩
    exact ⟨b+k,Done.exit g m p one d,
      focus_bound g (rhs := rhs) (width_le g mem) one pow le zero⟩
  · intro s
    exact base g m s
  · intro t rhs s w _ ih
    change Choices g m s _ (mass m ([t] ++ w))
    rw [mass_append]
    exact cons g m (literal g m s t) ih
  · intro x rhs s u w d _ ih tail
    rw [mass_append]
    exact cons g m (child g m d ih) tail

theorem marked_branch {w : List T} (h : g.Generates w) (hw : 0 < mass m w) :
    ∃ k, Loop g m [] (some g.start) none k ∧ mass m w ≤ arity g ^ k := by
  obtain ⟨k,p,bound⟩ := descend g m h hw
  exact ⟨k,p,bound⟩

end CM.IG.Smith
