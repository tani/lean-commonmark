import CM.BlockProof

namespace CM.BlockGrammar

private theorem strip_blank_aux (xs : Chars) (col n : Nat) (h : xs.all space) :
    (stripColumns col n xs).blank := by
  induction xs generalizing col n with
  | nil => rfl
  | cons c cs ih =>
    have keep := h
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [stripColumns]
    split
    · exact keep
    · dsimp only
      split
      · simp only [Line.blank, List.all_append, h.2, Bool.and_true]
        rw [List.all_eq_true]
        intro x hx
        simp only [List.mem_replicate] at hx
        rw [hx.2]
        rfl
      · exact ih _ _ h.2

private theorem literal_bounds (kind : Literal) (src : Source) (path : Path)
    (start : Nat) (first : Line) (fuel pos : Nat) (out : Array String) :
    pos ≤ (literalBody kind src path start first fuel pos out).2 ∧
      (literalBody kind src path start first fuel pos out).2 ≤ pos + fuel := by
  induction fuel generalizing pos out with
  | zero => simp [literalBody]
  | succ n ih =>
    rw [literalBody]
    generalize (if pos == start then View.mk first none else view path src[pos]!) = v
    split
    · simp
    · split
      · simp
      · simp <;> omega
      · simp <;> omega
      · rename_i s _
        have := ih (pos+1) (out.push (s ++ "\n"))
        omega

private theorem html_go (e : HtmlEnd) (l : Line) (h : !l.blank) :
    (derive literalRules (.html e, l)).getD .stop ≠ .stop := by
  simp at h
  by_cases hc : e.closes (String.mk l.chars) = true <;>
    cases e <;> simp only [derive, literalRules, rule, h, List.findSome?_cons, hc,
      Bool.false_eq_true, ↓reduceIte] <;> simp

private theorem html_start (e : HtmlEnd) (src : Source) (path : Path)
    (pos : Nat) (first : Line) (fuel : Nat) (h : !first.blank) :
    pos < (literalBody (.html e) src path pos first (fuel+1) pos #[]).2 := by
  have go := html_go e first h
  rw [literalBody]
  simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  split
  · contradiction
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_self _
  · exact (literal_bounds _ _ _ _ _ _ _ _).1


theorem literal_progress (kind : Literal) (src : Source) (path : Path)
    (pos : Nat) (first : Line) (hpos : pos < src.size) (hn : !(first.strip 4).blank)
    (_hi : kind = .indented → (first.strip 4).col ≥ first.col + 4) :
    pos < (literal kind src path pos first).2 ∧ (literal kind src path pos first).2 ≤ src.size := by
  cases kind with
  | fence f =>
    have h := literal_bounds (.fence f) src path pos first (src.size - (pos+1)) (pos+1) #[]
    simp only [literal, Id.run, pure, Pure.pure]
    omega
  | indented =>
    have h := literal_bounds .indented src path pos first (src.size - pos) pos #[]
    simp only [literal, Id.run, pure, Pure.pure]
    omega
  | html e =>
    have h := literal_bounds (.html e) src path pos first (src.size - pos) pos #[]
    have hb : !first.blank := by
      by_cases b : first.blank
      · have hb : (first.strip 4).blank := strip_blank_aux _ _ _ b
        simp [hb] at hn
      · simp [b]
    have lo : pos < (literalBody (.html e) src path pos first (src.size - pos) pos #[]).2 := by
      rw [show src.size - pos = (src.size - pos - 1) + 1 by omega]
      exact html_start _ _ _ _ _ _ hb
    simp only [literal, Id.run, pure, Pure.pure]
    omega

end CM.BlockGrammar
