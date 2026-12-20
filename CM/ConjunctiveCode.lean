import CM.ConjunctiveSearch

/-! A conjunction commutes with a uniquely decodable substitution.
Both sides of a successful conjunction must decode to the same word. -/
namespace CM.CIG.Code

variable {N F T U : Type}
def literal : List U → Expr N F U
  | [] => .eps
  | a::w => .read a (literal w)

theorem lit_iff (g : Grammar N F U) (s) (u v : List U) :
    Derives g (literal u) s v ↔ v = u := by
  induction u generalizing v with
  | nil => simp [literal]
  | cons a u ih => cases v <;> simp [literal,ih,eq_comm]

variable (g : Grammar N F T) (f : T → List U) (l r : List U)

def lift : Expr N F T → Expr (Option N) F U
  | .fail => .fail
  | .eps => .eps
  | .call x => .call (some x)
  | .read a p => .cat (literal (f a)) (lift p)
  | .alt p q => .alt (lift p) (lift q)
  | .cat p q => .cat (lift p) (lift q)
  | .both p q => .both (lift p) (lift q)
  | .push k p => .push k (lift p)
  | .pop k p => .pop k (lift p)

def compile : Grammar (Option N) F U where
  names := none :: g.names.map some
  complete := by intro x; cases x <;> simp [g.complete]
  start := none
  rhs
    | none => .cat (literal l) (.cat (.call (some g.start)) (literal r))
    | some x => lift f (g.rhs x)

local notation "G" => compile g f l r

theorem encode {s w p} (h : Derives g p s w) :
    Derives G (lift f p) s (w.flatMap f) := by
  induction h with
  | eps => exact .eps
  | call _ ih => exact .call ih
  | read _ ih => exact .cat ((lit_iff ..).mpr rfl) ih
  | cat _ _ x y => rw [List.flatMap_append]; exact .cat x y
  | left _ x => exact .left x
  | right _ x => exact .right x
  | both _ _ x y => exact .both x y
  | push _ x => exact .push x
  | pop _ x => exact .pop x

variable [DecidableEq F] [DecidableEq U]
variable (inj : ∀ a b : List T, a.flatMap f = b.flatMap f → a = b)
include inj

theorem decode {n s w} {p : Expr N F T} (h : Grammar.search G n (lift f p) s w = true) :
    ∃ v, Derives g p s v ∧ w = v.flatMap f := by
  induction n generalizing s w p with
  | zero => simp [Grammar.search] at h
  | succ n ih =>
    cases p with
    | fail => simp [lift,Grammar.search] at h
    | eps => exact ⟨[],.eps,(eps _).mp (Grammar.sound h)⟩
    | call x =>
      change Grammar.search G (n+1) (.call (some x)) _ _ = true at h
      rw [Grammar.search] at h
      obtain ⟨v,d,e⟩ := ih (p := g.rhs x) h
      exact ⟨_,.call d,e⟩
    | read a p =>
      simp only [lift,Grammar.search,List.any_eq_true,Bool.and_eq_true] at h
      obtain ⟨i,_,a₁,b⟩ := h
      obtain ⟨v,d,e⟩ := ih b
      have t := (lit_iff ..).mp (Grammar.sound a₁)
      exact ⟨a::v,.read d,by rw [List.flatMap_cons,← t,← e,List.take_append_drop]⟩
    | cat p q =>
      simp only [lift,Grammar.search,List.any_eq_true,Bool.and_eq_true] at h
      obtain ⟨i,_,a,b⟩ := h
      obtain ⟨u,d,e⟩ := ih a
      obtain ⟨v,c,t⟩ := ih b
      exact ⟨_,.cat d c,by rw [List.flatMap_append,← e,← t,List.take_append_drop]⟩
    | alt p q =>
      simp only [lift,Grammar.search,Bool.or_eq_true] at h
      rcases h with a | a
      · obtain ⟨v,d,e⟩ := ih a; exact ⟨_,.left d,e⟩
      · obtain ⟨v,d,e⟩ := ih a; exact ⟨_,.right d,e⟩
    | both p q =>
      simp only [lift,Grammar.search,Bool.and_eq_true] at h
      obtain ⟨u,d,e⟩ := ih h.1
      obtain ⟨v,c,t⟩ := ih h.2
      have := inj u v (e.symm.trans t)
      subst v
      exact ⟨_,.both d c,e⟩
    | push k p =>
      rw [lift,Grammar.search] at h
      obtain ⟨v,d,e⟩ := ih h
      exact ⟨_,.push d,e⟩
    | pop k p =>
      cases s with
      | nil => simp [lift,Grammar.search] at h
      | cons j s =>
        simp [lift,Grammar.search] at h
        obtain ⟨v,d,e⟩ := ih h.2
        have eq := h.1
        subst j
        exact ⟨_,.pop d,e⟩

theorem compile_iff (w : List U) :
    Grammar.Generates G w ↔ ∃ v, g.Generates v ∧ w = l ++ v.flatMap f ++ r := by
  rw [Grammar.Generates,unfold_call]
  change Derives G (.cat (literal l) (.cat (lift f (.call g.start)) (literal r))) [] w ↔ _
  simp only [cat,lit_iff]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,h,rfl⟩
    obtain ⟨n,b⟩ := Grammar.complete_search h
    obtain ⟨v,d,e⟩ := decode g f _ _ inj (b n (Nat.le_refl _))
    exact ⟨v,d,by simp [e]⟩
  · rintro ⟨v,d,rfl⟩
    exact ⟨l,_,List.append_assoc ..,rfl,_,r,rfl,encode g f l r d,rfl⟩

end CM.CIG.Code
