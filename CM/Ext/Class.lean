import CM.Indexed

/-!
# Literal expansion of a typed character classifier

The source alphabet is explicitly finite. A projection assigns each source
letter one terminal class. The grammar written over classes can use arbitrary
indexed productions, including epsilon and repeated children. A separate
literal grammar independently instantiates every terminal slot. This is a
proof construction only. The executable parser keeps the original classes.
-/
namespace CM.IG.Classes

/-- Finite list of Unicode scalar values, excluding the surrogate range. -/
noncomputable def chars : List Char :=
  ((List.range 0x110000).filter (fun n => decide n.isValidChar)).map Char.ofNat

theorem mem_chars (c : Char) : c ∈ chars := by
  have h : c.toNat.isValidChar := c.valid
  refine List.mem_map.mpr ⟨c.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,
    decide_eq_true h⟩,Char.ofNat_toNat c⟩
  unfold Nat.isValidChar at h
  omega

variable {N F T A : Type} [DecidableEq T]
variable (g : Grammar N F T) (alphabet : List A) (token : A → T)

/-- For each symbol of a right-hand side, independently choose a literal
representative. The nonterminal and stack alphabets stay unchanged. -/
def forms : Form N T → List (Form N A)
  | [] => [[]]
  | .inl x :: ts => (forms ts).map (.inl x :: ·)
  | .inr t :: ts =>
    (alphabet.filter (fun a => decide (token a = t))).flatMap fun a =>
      (forms ts).map (.inr a :: ·)

def expand : Rule N F T → List (Rule N F A)
  | .copy x ts => (forms alphabet token ts).map (.copy x)
  | .push x y f => [.push x y f]
  | .pop x f ts => (forms alphabet token ts).map (.pop x f)

def compile : Grammar N F A :=
  ⟨g.start,g.rules.flatMap (expand alphabet token)⟩

def projectForm (rhs : Form N A) : Form N T := rhs.map (Sum.map id token)

def project : Rule N F A → Rule N F T
  | .copy x ts => .copy x (projectForm token ts)
  | .push x y f => .push x y f
  | .pop x f ts => .pop x f (projectForm token ts)

private theorem mem_forms (all : ∀ a, a ∈ alphabet) (ts : Form N T) (us : Form N A) :
    us ∈ forms alphabet token ts ↔ projectForm token us = ts := by
  induction ts generalizing us with
  | nil => cases us <;> simp [forms,projectForm]
  | cons x ts ih =>
    cases x <;> cases us with
    | nil => simp [forms,projectForm]
    | cons y us =>
      cases y <;> simp [forms,all,ih,projectForm,Sum.map] <;>
        simp only [and_comm,eq_comm]

private theorem mem_expand (all : ∀ a, a ∈ alphabet) (r : Rule N F T) (u : Rule N F A) :
    u ∈ expand alphabet token r ↔ project token u = r := by
  cases r <;> cases u <;> simp [expand,project,mem_forms alphabet token all, eq_comm]
  · rw [and_comm]
  · constructor
    · rintro ⟨a,ha,hx,hf,rfl⟩
      exact ⟨hx,hf,ha⟩
    · rintro ⟨hx,hf,ha⟩
      exact ⟨_,ha,hx,hf,rfl⟩

theorem rule_iff (all : ∀ a, a ∈ alphabet) (r : Rule N F A) :
    r ∈ (compile g alphabet token).rules ↔ project token r ∈ g.rules := by
  simp [compile,mem_expand alphabet token all]

theorem sound (all : ∀ a, a ∈ alphabet) {x : N} {s : List F} {w : List A}
    (h : (compile g alphabet token).Derives x s w) :
    g.Derives x s (w.map token) := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => g.Derives x s (w.map token))
    (motive_2 := fun s rhs w _ => g.Expands s (projectForm token rhs) (w.map token))
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s u mem _ ih
    exact .copy ((rule_iff g alphabet token all _).mp mem) ih
  · intro x y f s u mem _ ih
    exact .push ((rule_iff g alphabet token all _).mp mem) ih
  · intro x f rhs s u mem _ ih
    exact .pop ((rule_iff g alphabet token all _).mp mem) ih
  · intro s
    exact .nil
  · intro t rhs s u _ ih
    exact .terminal ih
  · intro x rhs s u v _ _ ih1 ih2
    rw [List.map_append]
    exact .child ih1 ih2

theorem complete (all : ∀ a, a ∈ alphabet) {x : N} {s : List F} {u : List T}
    (h : g.Derives x s u) :
    ∀ w, w.map token = u → (compile g alphabet token).Derives x s w := by
  let g' := compile g alphabet token
  refine Grammar.Derives.rec
    (motive_1 := fun x s u _ => ∀ w, List.map token w = u → g'.Derives x s w)
    (motive_2 := fun s rhs u _ => ∀ w, List.map token w = u →
      ∃ r, projectForm token r = rhs ∧ g'.Expands s r w)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s u mem _ ih w eq
    obtain ⟨r,rfl,d⟩ := ih w eq
    exact .copy ((rule_iff g alphabet token all (.copy x r)).mpr mem) d
  · intro x y f s u mem _ ih w eq
    exact .push ((rule_iff g alphabet token all (.push x y f)).mpr mem) (ih w eq)
  · intro x f rhs s u mem _ ih w eq
    obtain ⟨r,rfl,d⟩ := ih w eq
    exact .pop ((rule_iff g alphabet token all (.pop x f r)).mpr mem) d
  · intro s w eq
    have : w = [] := List.map_eq_nil_iff.mp eq
    subst w
    exact ⟨[],rfl,.nil⟩
  · intro t rhs s u _ ih w eq
    cases w with
    | nil => contradiction
    | cons a as =>
      rw [List.map_cons,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      obtain ⟨r,rfl,d⟩ := ih as eq
      exact ⟨.inr a :: r,rfl,.terminal d⟩
  · intro x rhs s u v _ _ ih1 ih2 w eq
    obtain ⟨a,b,rfl,ha,hb⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨r,rfl,d⟩ := ih2 b hb
    exact ⟨.inl x :: r,rfl,.child (ih1 a ha) d⟩

theorem derives_iff (all : ∀ a, a ∈ alphabet) (x : N) (s : List F) (w : List A) :
    (compile g alphabet token).Derives x s w ↔ g.Derives x s (w.map token) :=
  ⟨sound g alphabet token all, fun d => complete g alphabet token all d w rfl⟩

theorem compile_iff (all : ∀ a, a ∈ alphabet) (w : List A) :
    (compile g alphabet token).Generates w ↔ g.Generates (w.map token) :=
  derives_iff g alphabet token all g.start [] w

end CM.IG.Classes
