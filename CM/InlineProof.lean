import CM.Inline
import CM.Judgment
import CM.LexProof

/-! Every inline production consumes a nonempty prefix of the input.
Consequently the scanner reaches the empty suffix; we characterize its
result by a finite derivation with no fuel parameter. -/
namespace CM.InlineGrammar

private theorem loop_suffix (p : Char → Bool) (xs acc : Chars) :
    (List.span.loop p xs acc).2 <:+ xs := by
  induction xs generalizing acc with
  | nil => exact List.suffix_refl []
  | cons x xs ih =>
    rw [List.span.loop]
    cases hx : p x
    · exact List.suffix_refl _
    · exact (ih (x :: acc)).trans (List.suffix_cons x xs)

private theorem span_suffix (p : Char → Bool) (xs : Chars) :
    (xs.span p).2 <:+ xs := loop_suffix p xs []

private theorem span_head (x : Char) (xs : Chars) :
    ((x :: xs).span (· == x)).2 <:+ xs := by
  simp only [List.span, List.span.loop, beq_self_eq_true]
  exact loop_suffix _ _ _

private theorem seek_suffix {width n : Nat} {acc xs v ys : Chars}
    (h : seekTicks width n acc xs = some (v, ys)) : ys <:+ xs := by
  induction xs generalizing n acc with
  | nil =>
    rw [seekTicks] at h
    split at h
    · cases h; exact List.suffix_refl _
    · contradiction
  | cons c xs ih =>
    rw [seekTicks] at h
    split at h
    · exact (ih h).trans (List.suffix_cons c xs)
    · split at h
      · cases h; exact List.suffix_refl _
      · exact (ih h).trans (List.suffix_cons c xs)

def StepOK (f : State → Option State) : Prop :=
  ∀ {s t}, f s = some t → t.rest <:+ s.rest ∧ t.rest.length < s.rest.length

private theorem consumed {x : Char} {xs ys : Chars} (h : ys <:+ xs) :
    ys <:+ x :: xs ∧ ys.length < (x :: xs).length :=
  ⟨h.trans (List.suffix_cons _ _), Nat.lt_succ_of_le h.length_le⟩

private theorem progress_text : StepOK textRule := by
  intro s t h
  unfold textRule at h
  split at h
  · rename_i c tail eq
    cases h
    rw [eq]
    exact consumed (span_suffix _ _)
  · contradiction

private theorem progress_escape : StepOK escapeRule := by
  intro s t h
  unfold escapeRule at h
  split at h
  · rename_i c tail eq
    rw [eq]
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    split at h
    · cases h; exact consumed ((List.dropWhile_suffix _).trans (List.suffix_cons c tail))
    · simp only [Option.bind_eq_some, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact consumed (List.suffix_cons c tail)
  · contradiction

private theorem progress_entity : StepOK entityRule := by
  intro s t h
  unfold entityRule at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨v, ys⟩, e, rfl⟩ := h
    exact entity_progress e
  · contradiction

private theorem progress_code : StepOK codeRule := by
  intro s t h
  unfold codeRule at h
  split at h
  · rename_i tail eq
    split at h
    rename_i ticks remaining sp
    have sub := span_head '`' tail
    rw [← eq, sp] at sub
    split at h
    · rename_i body rest find
      cases h
      rw [eq]
      exact consumed ((seek_suffix find).trans sub)
    · cases h
      rw [eq]
      exact consumed sub
  · contradiction

private theorem progress_delimiter : StepOK delimiterRule := by
  intro s t h
  unfold delimiterRule at h
  split at h
  · rename_i c tail eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    rw [eq]
    exact consumed (span_head _ _)
  · contradiction

private theorem progress_open (image : Bool) : StepOK (openBracket image) := by
  intro s t h
  unfold openBracket at h
  split at h
  · rename_i tail eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    have sub : '[' :: tail <:+ s.rest := by
      rw [← eq]
      split
      · exact List.tail_suffix _
      · exact List.suffix_refl _
    exact ⟨(List.suffix_cons '[' tail).trans sub, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) sub.length_le⟩
  · contradiction

private theorem progress_break : StepOK breakRule := by
  intro s t h
  unfold breakRule at h
  split at h
  rename_i spaces rest sp
  split at h
  · rename_i _ tail
    cases h
    have sub := span_suffix (· == ' ') s.rest
    rw [sp] at sub
    have p := consumed (x := '\n') (xs := tail) (List.dropWhile_suffix (fun c => c == ' ' || c == '\t'))
    exact ⟨p.1.trans sub, Nat.lt_of_lt_of_le p.2 sub.length_le⟩
  · contradiction

private theorem progress_close
    (hl : ∀ {e t ys c}, derive linkRules e = some (t,ys,c) → ys <:+ e.after) :
    StepOK closeBracket := by
  intro s t h
  unfold closeBracket at h
  split at h
  · rename_i after eq
    rw [eq]
    split at h
    · dsimp only at h
      split at h
      · cases h; exact consumed (List.suffix_refl _)
      · split at h
        · rename_i dest tail prev hlink
          cases h; exact consumed (hl hlink)
        · cases h; exact consumed (List.suffix_refl _)
    · contradiction
  · contradiction

private theorem reference_suffix {e : LinkEnv} {t ys}
    (h : reference e = some (t,ys)) : ys <:+ e.after := by
  unfold reference at h
  split at h
  · rename_i key tail eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    exact (label_progress eq).1
  · simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, _, _, _, _, _, h⟩ := h
    split at h
    · rename_i tail eq
      cases h
      rw [eq]
      exact (List.suffix_cons ']' _).trans (List.suffix_cons '[' _)
    · cases h; exact List.suffix_refl _

private theorem link_suffix {e t ys c} (h : derive linkRules e = some (t,ys,c)) : ys <:+ e.after := by
  simp only [derive, linkRules, rule, List.findSome?_cons, List.findSome?_nil] at h
  split at h
  · rename_i p hp
    cases h
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hp
    obtain ⟨⟨_, _⟩, ht, _, rfl, _⟩ := hp
    exact (inlineTarget_progress ht).1
  · split at h
    · rename_i p hp
      cases h
      simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨⟨_, _⟩, ht, _, rfl, _⟩ := hp
      exact reference_suffix ht
    · contradiction

private theorem progress_auto : StepOK autoRule := by
  intro s t h
  unfold autoRule at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨v, disp, ys⟩, e, rfl⟩ := h
    exact autolink_progress e
  · contradiction

private theorem progress_html : StepOK htmlRule := by
  intro s t h
  unfold htmlRule at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨v, ys⟩, e, rfl⟩ := h
    exact rawHtml_progress e
  · contradiction

theorem step_progress {s t : State} (h : derive productions s = some t) :
    t.rest <:+ s.rest ∧ t.rest.length < s.rest.length := by
  obtain ⟨before,r,after,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have hr : r ∈ productions := by rw [eq]; simp
  simp only [productions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact progress_escape hit
  · exact progress_entity hit
  · exact progress_code hit
  · exact progress_auto hit
  · exact progress_html hit
  · exact progress_delimiter hit
  · exact progress_open true hit
  · exact progress_open false hit
  · exact progress_close link_suffix hit
  · exact progress_break hit
  · exact progress_text hit

theorem stopped_iff {s : State} : derive productions s = none ↔ s.rest = [] := by
  constructor
  · intro h
    have notText := List.findSome?_eq_none_iff.mp h
      (rule "Text → SpaceRun | Char Ordinary*" textRule) (by simp [productions])
    change textRule s = none at notText
    cases e : s.rest with
    | nil => rfl
    | cons c cs => simp [textRule, e] at notText
  · intro eq
    cases h : derive productions s with
    | none => rfl
    | some t =>
      have := (step_progress h).2
      simp [eq] at this

/-- Exhaustive derivation in the order fixed by the grammar. -/
inductive Derives : State → State → Prop
  | done {s} (h : s.rest = []) : Derives s s
  | step {s t final} (p : First productions s t) (rest : Derives t final) : Derives s final

theorem Derives.complete {s t} (h : Derives s t) : t.rest = [] := by
  induction h with
  | done h => exact h
  | step _ _ ih => exact ih

theorem scan_derives {s : State} {n : Nat} (h : s.rest.length ≤ n) : Derives s (scan n s) := by
  induction n generalizing s with
  | zero =>
    simp at h
    exact .done h
  | succ n ih =>
    rw [scan]
    split
    · rename_i eq
      exact .done (stopped_iff.mp eq)
    · rename_i next eq
      have := (step_progress eq).2
      exact .step (first_iff.mpr eq) (ih (by omega))

theorem Derives.unique {s t u} (ht : Derives s t) (hu : Derives s u) : t = u := by
  induction ht generalizing u with
  | done h =>
    cases hu with
    | done => rfl
    | step p _ =>
      have eq := first_iff.mp p
      rw [stopped_iff.mpr h] at eq
      contradiction
  | step p _ ih =>
    cases hu with
    | done h =>
      have eq := first_iff.mp p
      rw [stopped_iff.mpr h] at eq
      contradiction
    | step q tail =>
      cases p.functional q
      exact ih tail

theorem scan_iff {s t : State} {n : Nat} (h : s.rest.length ≤ n) :
    scan n s = t ↔ Derives s t :=
  ⟨fun eq => eq ▸ scan_derives h, fun d => (scan_derives h).unique d⟩

theorem scan_exhausts (s : State) : (scan s.rest.length s).rest = [] :=
  (scan_derives (s := s) (Nat.le_refl _)).complete

/-- Fuel-free specification of the inline syntax tree in its ambient
    definition environment. -/
def Generates (refs : Refs) (src : String) (ast : List Inline) : Prop :=
  ∃ t, Derives { refs, rest := src.toList } t ∧ resolve t.items = ast

theorem inlines_iff {refs : Refs} {src : String} {ast : List Inline} :
    inlines refs src = ast ↔ Generates refs src ast := by
  let s : State := { refs, rest := src.toList }
  have d : Derives s (scan src.length s) := scan_derives (Nat.le_refl _)
  constructor
  · intro h
    exact ⟨_, d, h⟩
  · rintro ⟨t, ht, h⟩
    rw [← d.unique ht] at h
    exact h

theorem generates_total (refs : Refs) (src : String) :
    ∃ ast, Generates refs src ast ∧ ∀ other, Generates refs src other → other = ast := by
  exact ⟨inlines refs src, inlines_iff.mp rfl, fun _ h => (inlines_iff.mpr h).symm⟩

end CM.InlineGrammar
