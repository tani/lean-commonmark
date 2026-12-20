import CM.MCFG
import CM.Counter
import CM.Bound

/-!
# Finite-state observations of arbitrary multiple context-free grammars

The product records, at each expression, two observer states per used
component and a distinct marker for each erased component. A merge guesses
an intermediate state. No weight can be counted twice. This gives an exact
projection to the two additive weights of a finite binary tree system.
-/

namespace CM.MCFG
namespace Product
variable {T Q : Type}
abbrev Edge (Q : Type) := Option (Q × Q)
abbrev Profile (Q : Type) := List (Edge Q)
abbrev State (T Q : Type) := TupleExpr T × Profile Q

/-- An erased component contributes neither weight. -/
inductive Read (o : Counter T Q) : Edge Q → List T → Nat → Nat → Prop where
  | skip {w} : Read o none w 0 0
  | take {p q w a b} : o.run p w = (q,a,b) → Read o (some (p,q)) w a b

inductive Tracks (o : Counter T Q) : Profile Q → Tuple T → Nat → Nat → Prop where
  | nil : Tracks o [] [] 0 0
  | cons {i is w ws a b c d} :
      Read o i w a b → Tracks o is ws c d →
      Tracks o (i :: is) (w :: ws) (a+c) (b+d)

variable {o : Counter T Q}

theorem Tracks.length {s : Profile Q} {ws a b} (t : Tracks o s ws a b) :
    s.length = ws.length := by
  induction t <;> simp_all

theorem Tracks.concat {s t : Profile Q} {xs ys a b c d}
    (u : Tracks o s xs a b) (v : Tracks o t ys c d) :
    Tracks o (s ++ t) (xs ++ ys) (a+c) (b+d) := by
  induction u with
  | nil => simpa
  | cons h _ ih =>
    simp only [Nat.add_assoc, List.cons_append]
    exact .cons h ih

theorem Tracks.split {s : Profile Q} {xs ys a b} (u : Tracks o s (xs ++ ys) a b) :
    ∃ l r c d e f, s = l ++ r ∧ a = c+e ∧ b = d+f ∧
      Tracks o l xs c d ∧ Tracks o r ys e f := by
  induction xs generalizing s a b with
  | nil => exact ⟨[],s,0,0,a,b,rfl,by simp,by simp,.nil,u⟩
  | cons x xs ih =>
    rw [List.cons_append] at u
    cases u with
    | cons h t =>
      obtain ⟨l,r,c,d,e,f,rfl,rfl,rfl,k,v⟩ := ih t
      exact ⟨_,_,_,_,_,_,rfl,by omega,by omega,.cons h k,v⟩

theorem Tracks.single {s : Profile Q} {w a b} (u : Tracks o s [w] a b) :
    ∃ i, s = [i] ∧ Read o i w a b := by
  cases u with
  | cons r u => cases u; exact ⟨_,rfl,r⟩

theorem Tracks.wrap {i : Edge Q} {w a b} (u : Read o i w a b) :
    Tracks o [i] [w] a b := .cons u .nil

inductive Join : Edge Q → Edge Q → Edge Q → Prop
  | erased : Join none none none
  | middle {p q r : Q} : Join (some (p,r)) (some (p,q)) (some (q,r))

theorem Join.sound {i l r : Edge Q} {x y a b c d} (j : Join i l r)
    (u : Read o l x a b) (v : Read o r y c d) :
    Read o i (x ++ y) (a+c) (b+d) := by
  cases j with
  | erased => cases u; cases v; exact .skip
  | middle =>
    cases u with
    | take h =>
      cases v with
      | take k =>
        apply Read.take
        simp only [Counter.run_append, h, k]

theorem Read.cut {i : Edge Q} {x y a b} (u : Read o i (x ++ y) a b) :
    ∃ l r c d e f, Join i l r ∧ Read o l x c d ∧ Read o r y e f ∧ a = c+e ∧ b = d+f := by
  cases u with
  | skip => exact ⟨_,_,_,_,_,_,.erased,.skip,.skip,rfl,rfl⟩
  | @take p q _ _ _ h =>
    obtain ⟨m,c,d,u⟩ : ∃ m c d, o.run p x = (m,c,d) := by
      obtain ⟨m,c,d⟩ := o.run p x
      exact ⟨_,_,_,rfl⟩
    obtain ⟨n,e,f,v⟩ : ∃ n e f, o.run m y = (n,e,f) := by
      obtain ⟨n,e,f⟩ := o.run m y
      exact ⟨_,_,_,rfl⟩
    simp only [Counter.run_append, u, v, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_,_,_,_,_,_,.middle,.take u,.take v,rfl,rfl⟩

def edges (o : Counter T Q) :=
  (none : Edge Q) :: o.states.flatMap fun p => o.states.map fun q => some (p,q)

def profiles (o : Counter T Q) : Nat → List (Profile Q)
  | 0 => [[]]
  | n+1 => (edges o).flatMap (fun j => (profiles o n).map (j :: ·))

theorem profiles_mem (o : Counter T Q) (is : Profile Q) : is ∈ profiles o is.length := by
  induction is with
  | nil => simp [profiles]
  | cons j js ih =>
    have h : j ∈ edges o := by
      rcases j with _ | ⟨p,q⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨p,o.all p,List.mem_map.mpr ⟨q,o.all q,rfl⟩⟩)
    exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

inductive Leaf (o : Counter T Q) : State T Q → Nat → Nat → Prop where
  | eps {j a b} : Read o j [] a b → Leaf o (.eps,[j]) a b
  | lit {t j a b} : Read o j [t] a b → Leaf o (.lit t,[j]) a b

inductive One (g : MCFG T) : State T Q → State T Q → Prop where
  | call {x e s} : (x,e) ∈ g.rules → One g (.call x e.arity,s) (e,s)
  | swap {e i j s} : One g (.swap e,j::i::s) (e,i::j::s)
  | rot {e i s} : One g (.rot e,s ++ [i]) (e,i::s)
  | merge {e i l r s} : Join i l r → One g (.merge e,i::s) (e,l::r::s)
  | drop {e s} : One g (.drop e,s) (e,none::s)

inductive Two : State T Q → State T Q → State T Q → Prop where
  | prod {l r s t} : Two (.prod l r,s ++ t) (l,s) (r,t)

def system (g : MCFG T) (o : Counter T Q) : Bound.System (State T Q) where
  states := g.nodes.flatMap fun e => (profiles o e.arity).map fun s => (e,s)
  base := Leaf o
  one := One g
  two := Two
  cap := o.cap
  base_le := by
    intro x a b leaf
    cases leaf with
    | eps h =>
      cases h with
      | skip => omega
      | take h => simp [Counter.run] at h; omega
    | @lit t _ _ _ h =>
      cases h with
      | skip => omega
      | @take p _ _ _ _ h =>
        have := o.bound p t
        simp [Counter.run] at h
        rw [← h.2.2]
        exact this

variable {g : MCFG T}

theorem state_exists {e : TupleExpr T} {u : Tuple T} {s a b}
    (h : g.Yields e u) (n : e ∈ g.nodes) (k : Tracks o s u a b) :
    (e,s) ∈ (system g o).states := by
  have eq : s.length = e.arity := k.length.trans h.length
  have hm := profiles_mem o s
  rw [eq] at hm
  exact List.mem_flatMap.mpr ⟨e,n,List.mem_map.mpr ⟨_,hm,rfl⟩⟩

theorem project {e : TupleExpr T} {u : Tuple T} {s a b}
    (h : g.Yields e u) (n : e ∈ g.nodes) (k : Tracks o s u a b) :
    Bound.Derives (system g o) (e,s) a b := by
  induction h generalizing s a b with
  | eps =>
    have m := state_exists (Yields.eps (g:=g)) n k
    obtain ⟨j,rfl,f⟩ := k.single
    exact .leaf m (Leaf.eps f)
  | lit =>
    have m := state_exists (Yields.lit (g:=g)) n k
    obtain ⟨j,rfl,f⟩ := k.single
    exact .leaf m (Leaf.lit f)
  | call mem child ih =>
    exact .unary (state_exists (.call mem child) n k) (One.call mem)
      (ih (g.call_child mem) k)
  | @prod l r u v left right ihl ihr =>
    have m := state_exists (.prod left right) n k
    obtain ⟨sl,sr,c,d,e,f,rfl,rfl,rfl,kl,kr⟩ := k.split
    have ml := g.child (k:=l) n (by simp [TupleExpr.sub,l.self_mem_sub])
    have mr := g.child (k:=r) n (by simp [TupleExpr.sub,r.self_mem_sub])
    exact .binary m Two.prod (ihl ml kl) (ihr mr kr)
  | @swap e x y zs c ih =>
    have m := state_exists (.swap c) n k
    have ne := g.child (k:=e) n (by simp [TupleExpr.sub, e.self_mem_sub])
    cases k with
    | cons hy k =>
      cases k with
      | cons hx k =>
        refine .unary m One.swap (ih ne ?_)
        simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
          Tracks.cons hx (.cons hy k)
  | @rot e x zs c ih =>
    have m := state_exists (.rot c) n k
    have ne := g.child (k:=e) n (by simp [TupleExpr.sub, e.self_mem_sub])
    obtain ⟨sl,sr,a,b,d,f,rfl,rfl,rfl,kl,kr⟩ := k.split
    obtain ⟨j,rfl,hx⟩ := kr.single
    refine .unary m One.rot (ih ne ?_)
    simpa only [Nat.add_comm] using Tracks.cons hx kl
  | @merge e x y zs c ih =>
    have m := state_exists (.merge c) n k
    have ne := g.child (k:=e) n (by simp [TupleExpr.sub, e.self_mem_sub])
    cases k with
    | cons hxy k =>
      obtain ⟨l,r,_,_,_,_,j,hx,hy,rfl,rfl⟩ := hxy.cut
      refine .unary m (One.merge j) (ih ne ?_)
      simpa only [Nat.add_assoc] using Tracks.cons hx (.cons hy k)
  | @drop e x zs c ih =>
    have m := state_exists (.drop c) n k
    have ne := g.child (k:=e) n (by simp [TupleExpr.sub, e.self_mem_sub])
    refine .unary m One.drop (ih ne ?_)
    simpa using Tracks.cons (Read.skip (o:=o) (w:=x)) k

theorem recover {z : State T Q} {a b} (d : Bound.Derives (system g o) z a b) :
    ∃ u, g.Yields z.1 u ∧ Tracks o z.2 u a b := by
  induction d with
  | leaf _ mem =>
    change Leaf _ _ _ _ at mem
    cases mem with
    | eps r => exact ⟨_, .eps, Tracks.wrap r⟩
    | lit r => exact ⟨_, .lit, Tracks.wrap r⟩
  | unary _ mem _ ih =>
    change One _ _ _ at mem
    cases mem with
    | call h =>
      obtain ⟨u,du,k⟩ := ih
      exact ⟨u,.call h du,k⟩
    | swap =>
      obtain ⟨u,du,k⟩ := ih
      cases k with
      | cons h k =>
        cases k with
        | cons j k =>
          refine ⟨_, .swap du, ?_⟩
          simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
            Tracks.cons j (.cons h k)
    | rot =>
      obtain ⟨u,du,k⟩ := ih
      cases k with
      | cons h k =>
        refine ⟨_, .rot du, ?_⟩
        simpa only [Nat.add_comm] using k.concat (Tracks.wrap h)
    | merge h =>
      obtain ⟨u,du,k⟩ := ih
      cases k with
      | cons r k =>
        cases k with
        | cons v k =>
          refine ⟨_, .merge du, ?_⟩
          simpa only [Nat.add_assoc] using Tracks.cons (h.sound r v) k
    | drop =>
      obtain ⟨u,du,k⟩ := ih
      cases k with
      | cons h k =>
        cases h
        exact ⟨_,.drop du,by simpa using k⟩
  | binary _ mem _ _ ih₁ ih₂ =>
    change Two _ _ _ at mem
    cases mem with
    | prod =>
      obtain ⟨u,du,ku⟩ := ih₁
      obtain ⟨v,dv,kv⟩ := ih₂
      exact ⟨_, .prod du dv, ku.concat kv⟩

theorem root_iff (g : MCFG T) (o : Counter T Q) (p q : Q) (a b : Nat) :
    Bound.Derives (system g o) (.call g.start 1,[some (p,q)]) a b ↔
    ∃ w, g.Generates w ∧ o.run p w = (q,a,b) := by
  constructor
  · intro h
    obtain ⟨u,du,k⟩ := recover h
    cases k with
    | cons r k =>
      cases k
      cases r with
      | take eq => exact ⟨_, du, eq⟩
  · rintro ⟨w,hw,read⟩
    exact project hw List.mem_cons_self (Tracks.wrap (.take read))

end Product
end CM.MCFG

namespace CM.MCFG
variable {T Q : Type}

/-- If every fiber of the first count has a finite bound on the second
count, a single affine bound works for all accepted MCFG words. -/
theorem bounded (g : MCFG T) (o : Counter T Q) (p q : Q)
    (h : ∀ a, ∃ n, ∀ b w, g.Generates w → o.run p w = (q,a,b) → b ≤ n) :
    ∃ K, ∀ a b w, g.Generates w → o.run p w = (q,a,b) → b ≤ K*(a+1) := by
  obtain ⟨K,hK⟩ := Bound.bounded (Product.system g o) (.call g.start 1,[some (p,q)]) (by
    intro a
    obtain ⟨n,m⟩ := h a
    refine ⟨n,?_⟩
    intro b k
    obtain ⟨w,d,f⟩ := (Product.root_iff _ _ _ _ _ _).mp k
    exact m b w d f)
  exact ⟨K,fun a b w d f => hK a b ((Product.root_iff _ _ _ _ _ _).mpr ⟨w,d,f⟩)⟩
end CM.MCFG
