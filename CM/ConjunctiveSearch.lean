import CM.Conjunctive

namespace CM.CIG.Grammar
variable {N F T : Type} [DecidableEq F] [DecidableEq T] (g : Grammar N F T)

/-- Depth means derivation height, not consumed input length. A conjunction
receives a copy of the same stack and the exact same span in both calls. -/
def search : Nat → Expr N F T → List F → List T → Bool
  | 0, _, _, _ => false
  | _+1, .fail, _, _ => false
  | _+1, .eps, _, w => w.isEmpty
  | n+1, .call x, s, w => search n (g.rhs x) s w
  | n+1, .read a p, s, b::w => a == b && search n p s w
  | _+1, .read .., _, [] => false
  | n+1, .cat p q, s, w =>
    (List.range (w.length+1)).any fun i =>
      search n p s (w.take i) && search n q s (w.drop i)
  | n+1, .alt p q, s, w => search n p s w || search n q s w
  | n+1, .both p q, s, w => search n p s w && search n q s w
  | n+1, .push f p, s, w => search n p (f::s) w
  | n+1, .pop f p, k::s, w => f == k && search n p s w
  | _+1, .pop .., [], _ => false

variable {g} {s : List F} {w : List T} {p : Expr N F T}

theorem sound {n} (h : g.search n p s w = true) : Derives g p s w := by
  induction n generalizing p s w with
  | zero => simp [search] at h
  | succ n ih =>
    cases p with
    | fail => simp [search] at h
    | eps => simpa [search] using h
    | call => rw [search] at h; exact .call (ih h)
    | read a r =>
      cases w with
      | nil => simp [search] at h
      | cons b t =>
        simp [search] at h
        exact (read_cons _).mpr ⟨h.1,ih h.2⟩
    | cat p q =>
      simp only [search,List.any_eq_true,Bool.and_eq_true] at h
      obtain ⟨i,_,l,r⟩ := h
      exact (CIG.cat _).mpr ⟨_,_,(List.take_append_drop i w).symm,ih l,ih r⟩
    | alt =>
      simp [search] at h
      exact h.elim (fun e => .left (ih e)) (fun e => .right (ih e))
    | both =>
      simp [search] at h
      exact .both (ih h.1) (ih h.2)
    | push => rw [search] at h; exact .push (ih h)
    | pop =>
      cases s with
      | nil => simp [search] at h
      | cons k t =>
        simp [search] at h
        exact (CIG.pop _).mpr ⟨h.1,ih h.2⟩

theorem complete_search (h : Derives g p s w) :
    ∃ k, ∀ n ≥ k, g.search n p s w = true := by
  induction h with
  | eps =>
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    · rfl
  | call _ ih | read _ ih | push _ ih | pop _ ih | left _ ih | right _ ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+1,?_⟩
    rintro (_|n) hn
    · omega
    · simp [search,hk n (by omega)]
  | both _ _ il ir =>
    obtain ⟨i,li⟩ := il
    obtain ⟨j,rj⟩ := ir
    refine ⟨max i j + 1,?_⟩
    rintro (_|n) hn
    · omega
    · simp [search,li n (by omega),rj n (by omega)]
  | @cat p s u q v _ _ il ir =>
    obtain ⟨i,li⟩ := il
    obtain ⟨j,rj⟩ := ir
    refine ⟨max i j + 1,?_⟩
    rintro (_|n) hn
    · omega
    · rw [search,List.any_eq_true]
      refine ⟨u.length,List.mem_range.mpr (by simp; omega),?_⟩
      simp [li n (by omega),rj n (by omega)]

theorem iff_search (g : Grammar N F T) (w : List T) :
    g.Generates w ↔ ∃ n, g.search n (.call g.start) [] w = true := by
  constructor
  · intro h
    obtain ⟨n,f⟩ := complete_search h
    exact ⟨n,f n (Nat.le_refl _)⟩
  · rintro ⟨_,h⟩; exact sound h

end CM.CIG.Grammar
