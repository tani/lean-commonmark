import Std

/-!
# Finite Aho indexed grammars

The left end of a stack is its top. A copy rule gives every nonterminal
in its right-hand side the entire current stack. A pop rule does the same
with the tail, after checking a particular top symbol. A push rule has a
single child. No guards, priorities, side effects or host-language functions
are part of the production syntax. The rule list bounds the effective
alphabets, even when the Lean types containing their symbols are infinite.
-/
namespace CM.IG

abbrev Form (N T : Type) := List (N ⊕ T)

inductive Rule (N F T : Type) where
  | copy (lhs : N) (rhs : Form N T)
  | push (lhs child : N) (flag : F)
  | pop (lhs : N) (flag : F) (rhs : Form N T)
  deriving DecidableEq, Repr

structure Grammar (N F T : Type) where
  start : N
  rules : List (Rule N F T)
  deriving Repr

namespace Grammar
variable {N F T : Type} (g : Grammar N F T)

mutual
  inductive Derives : N → List F → List T → Prop where
    | copy {x rhs s w} (mem : .copy x rhs ∈ g.rules) (children : Expands s rhs w) :
        Derives x s w
    | push {x y f s w} (mem : .push x y f ∈ g.rules) (child : Derives y (f :: s) w) :
        Derives x s w
    | pop {x f rhs s w} (mem : .pop x f rhs ∈ g.rules) (children : Expands s rhs w) :
        Derives x (f :: s) w

  inductive Expands : List F → Form N T → List T → Prop where
    | nil {s} : Expands s [] []
    | terminal {t rhs s w} (rest : Expands s rhs w) : Expands s (.inr t :: rhs) (t :: w)
    | child {x rhs s u w} (child : Derives x s u) (rest : Expands s rhs w) :
        Expands s (.inl x :: rhs) (u ++ w)
end

def Generates (w : List T) : Prop := g.Derives g.start [] w

abbrev Pending (N F T : Type) := List ((N × List F) ⊕ T)

def instantiate (s : List F) (rhs : Form N T) : Pending N F T :=
  rhs.map (Sum.map (fun x => (x, s)) id)

/-- A pending word contains its own stack per nonterminal. -/
inductive Yields : Pending N F T → List T → Prop where
  | nil : Yields [] []
  | terminal {t q w} (rest : Yields q w) : Yields (.inr t :: q) (t :: w)
  | child {x q s u w} (child : g.Derives x s u) (rest : Yields q w) :
      Yields (.inl (x, s) :: q) (u ++ w)

theorem decompose {s : List F} {rhs : Form N T} {q : Pending N F T} {w : List T}
    (h : g.Yields (instantiate s rhs ++ q) w) :
    ∃ u v, g.Expands s rhs u ∧ g.Yields q v ∧ w = u ++ v := by
  induction rhs generalizing w with
  | nil => exact ⟨[], w, .nil, h, rfl⟩
  | cons a as ih =>
    cases a with
    | inr t =>
      cases h with
      | terminal hy =>
        obtain ⟨u,v,hu,hv,rfl⟩ := ih hy
        exact ⟨_, _, .terminal hu, hv, rfl⟩
    | inl x =>
      cases h with
      | child hx hy =>
        obtain ⟨u,v,hu,hv,rfl⟩ := ih hy
        exact ⟨_, _, .child hx hu, hv, (List.append_assoc ..).symm⟩

variable [DecidableEq N] [DecidableEq F] [DecidableEq T]

/-- Execute a leftmost derivation certificate. A certificate names each
rule once per occurrence, in preorder. Terminals are matched automatically.
Every rule application shortens the certificate and every terminal match
shortens the pending word. -/
def checkFromBy (isMember : Rule N F T → Bool) : List (Rule N F T) → Pending N F T → List T → Bool
  | [], [], [] => true
  | cert, .inr t :: q, a :: w => decide (a = t) && checkFromBy isMember cert q w
  | r :: cert, .inl (x, s) :: q, w =>
    isMember r &&
    match r with
    | .copy lhs rhs => decide (x = lhs) &&
        checkFromBy isMember cert (instantiate s rhs ++ q) w
    | .push lhs y f => decide (x = lhs) &&
        checkFromBy isMember cert (.inl (y, f :: s) :: q) w
    | .pop lhs f rhs =>
      match s with
      | [] => false
      | b :: tail => decide (x = lhs ∧ b = f) &&
          checkFromBy isMember cert (instantiate tail rhs ++ q) w
  | _, _, _ => false
termination_by cert q _ => (cert.length, q.length)

def checkBy (isMember : Rule N F T → Bool) (start : N)
    (cert : List (Rule N F T)) (word : List T) : Bool :=
  checkFromBy isMember cert [.inl (start, [])] word

abbrev checkFrom := checkFromBy (fun r => decide (r ∈ g.rules))

def check (cert : List (Rule N F T)) (word : List T) : Bool :=
  g.checkFrom cert [.inl (g.start, [])] word


theorem checkFrom_sound {cert q w} : g.checkFrom cert q w = true → g.Yields q w := by
  unfold checkFrom
  induction cert, q, w using checkFromBy.induct with
  | case1 => exact fun _ => .nil
  | case2 cert t q a w ih =>
    rw [checkFromBy, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨rfl,h⟩
    exact .terminal (ih h)
  | case3 r cert x s q w copyIH pushIH popIH =>
    cases r with
    | copy lhs rhs =>
      simp only [checkFromBy, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨mem, rfl, h⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := g.decompose (copyIH rhs h)
      exact .child (.copy mem hu) hv
    | push lhs y f =>
      simp only [checkFromBy, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨mem, rfl, h⟩
      cases pushIH y f h with
      | child a b => exact .child (.push mem a) b
    | pop lhs f rhs =>
      cases s with
      | nil => simp [checkFromBy]
      | cons a tail =>
        simp only [checkFromBy, Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨mem, ⟨rfl, rfl⟩, h⟩
        obtain ⟨u,v,hu,hv,rfl⟩ := g.decompose (popIH rhs tail h)
        exact .child (.pop mem hu) hv
  | case4 a b c h₁ h₂ h₃ => rw [checkFromBy.eq_7 _ _ _ _ h₃ h₂ h₁]; simp

private def Builds (p : Pending N F T) (u : List T) : Prop :=
  ∀ cert q w, g.checkFrom cert q w = true →
    ∃ cert', g.checkFrom cert' (p ++ q) (u ++ w) = true

theorem checkFrom_complete {x s u} (h : g.Derives x s u) :
    ∀ cert q w, g.checkFrom cert q w = true →
      ∃ cert', g.checkFrom cert' (.inl (x,s) :: q) (u ++ w) = true := by
  unfold checkFrom
  refine Derives.rec
    (motive_1 := fun x s u _ => g.Builds [.inl (x,s)] u)
    (motive_2 := fun s rhs u _ => g.Builds (instantiate s rhs) u)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s u mem _ ih cert q w ok
    obtain ⟨p,hp⟩ := ih cert q w ok
    refine ⟨.copy x rhs :: p, ?_⟩
    simp only [List.cons_append, List.nil_append, checkFrom, checkFromBy, mem, decide_true, Bool.true_and, hp]
  · intro x y f s u mem _ ih cert q w ok
    obtain ⟨p,hp⟩ := ih cert q w ok
    refine ⟨.push x y f :: p, ?_⟩
    simpa [checkFrom, checkFromBy, mem] using hp
  · intro x f rhs s u mem _ ih cert q w ok
    obtain ⟨p,hp⟩ := ih cert q w ok
    refine ⟨.pop x f rhs :: p, ?_⟩
    simpa [checkFrom, checkFromBy, mem] using hp
  · intro s cert q w ok
    exact ⟨cert,ok⟩
  · intro t rhs s u _ ih cert q w ok
    obtain ⟨p,hp⟩ := ih cert q w ok
    refine ⟨p, ?_⟩
    change g.checkFrom p (.inr t :: _) (t :: _) = true
    unfold checkFrom at *
    rw [checkFromBy]
    simpa using hp
  · intro x rhs s u v _ _ ih1 ih2 cert q w ok
    obtain ⟨p,hp⟩ := ih2 cert q w ok
    obtain ⟨p',hp'⟩ := ih1 _ _ _ hp
    refine ⟨p', ?_⟩
    rw [List.append_assoc]
    exact hp'

theorem check_sound {cert w} (h : g.check cert w = true) : g.Generates w := by
  cases g.checkFrom_sound h with
  | child child tail =>
    cases tail
    simpa [Generates] using child

theorem check_iff (w : List T) : (∃ cert, g.check cert w = true) ↔ g.Generates w := by
  constructor
  · rintro ⟨cert,h⟩
    exact g.check_sound h
  · intro d
    obtain ⟨p,hp⟩ := g.checkFrom_complete d [] [] [] (by rw [checkFrom, checkFromBy])
    exact ⟨p, by simpa [check] using hp⟩

/-- A compact membership decision may replace the explicit table if it
defines exactly the same finite set of productions. This is useful when
a grammar contains one production per Unicode scalar value. -/
theorem checkBy_eq_check (isMember : Rule N F T → Bool)
    (mem : ∀ r, isMember r = true ↔ r ∈ g.rules) (cert : List (Rule N F T)) (w : List T) :
    checkBy isMember g.start cert w = g.check cert w := by
  have eq : isMember = fun r => decide (r ∈ g.rules) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    rw [mem, decide_eq_true_eq]
  rw [eq]
  rfl

theorem checkBy_iff (isMember : Rule N F T → Bool)
    (mem : ∀ r, isMember r = true ↔ r ∈ g.rules) (w : List T) :
    (∃ cert, checkBy isMember g.start cert w = true) ↔ g.Generates w := by
  simp only [g.checkBy_eq_check isMember mem, g.check_iff]

end Grammar
end CM.IG
