import CM.BlockProof
import CM.SplitWeight
import CM.MarkerWeight
import CM.LiteralProgress
import CM.ParagraphProgress
namespace CM.BlockGrammar
set_option maxHeartbeats 900000

private def valid (l : Line) : Opening → Prop
  | .indented => (!(l.strip 4).blank) ∧ (l.strip 4).col ≥ l.col + 4
  | .html _ | .fence _ => (!(l.strip 4).blank) = true
  | .quote child => quoteMarker l = some child
  | .item m => marker l = some m
  | _ => True

private theorem opening_valid (v : View) : valid v.line (opening v false) := by
  let p := v.line.strip 4
  let x := Context.mk v p.chars (p.col - v.line.col) false
  change valid v.line ((derive openingRules x).getD .text)
  by_cases h : p.blank = true
  · have he : derive openingRules x = some .blank := by
      rw [openingRules, derive, List.findSome?_cons]
      have hx : x.cs.all space = true := h
      simp only [rule, hx, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
      rfl
    rw [he]
    trivial
  have hn : (!(v.line.strip 4).blank) = true := by simp [show (v.line.strip 4).blank = false from Bool.eq_false_iff.mpr h]
  cases he : derive openingRules x with
  | none => trivial
  | some result =>
    change valid v.line result
    obtain ⟨l₁, r, l₂, eq, hr, _⟩ := List.findSome?_eq_some_iff.mp he
    have mem : r ∈ openingRules := by simp [eq]
    simp only [openingRules, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [rule, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def,
      Option.some.injEq, x, Bool.false_eq_true, ↓reduceIte] at hr
    all_goals repeat obtain ⟨a, b, hr⟩ := hr
    all_goals first | exact hn | trivial | assumption | skip
    unfold guard at b
    split at b
    · exact ⟨hn, by change p.col ≥ _; omega⟩
    · contradiction

def ready (src : Source) (i : Input) (c : Cursor) : Prop :=
  c.pos < src.size ∧ (i.current src c.pos).missing = none ∧
    ¬(i.emptyItem && c.pos == i.idx + 1) = true

def rank (src : Source) (i : Input) (c : Cursor) : Nat :=
  weight (i.current src c.pos).line.chars

private def shape (src : Source) (i : Input) (c : Cursor) : Instruction → Prop
  | .stop => ¬ready src i c
  | .advance next => c.pos < next.pos ∧ next.pos ≤ src.size
  | .push child resume =>
    let start := child.beginAt c.refs
    ready src child start ∧ start.pos = c.pos ∧
    rank src child start < rank src i c ∧ (∀ body, (resume body).pos = body.pos)

private theorem push_ok (src : Source) (i : Input) (c : Cursor)
    (h : c.pos < src.size) (frame : Frame) (line : Line)
    (hw : weight line.chars < rank src i c) (resume : Cursor → Cursor)
    (r : ∀ body, (resume body).pos = body.pos) :
    shape src i c (.push ⟨i.path.push frame, c.pos, some line⟩ resume) := by
  unfold shape
  refine ⟨⟨h, ?_, ?_⟩, rfl, ?_, r⟩
  · simp [Input.beginAt, Input.current]
  · simp [Input.beginAt]
  · simpa [rank, Input.current, Input.beginAt] using hw

private theorem instruction_shape (src : Source) (i : Input) (c : Cursor) :
    shape src i c (instruction src i c) := by
  have hv := opening_valid (i.current src c.pos)
  unfold instruction
  split
  · exact fun hr => by have := hr.1; omega
  · rename_i h
    have hp : c.pos < src.size := by omega
    dsimp only
    split
    · intro hr
      rename_i hm
      simp [hr.2.1] at hm
    · split
      · split
        · exact fun hr => hr.2.2 (by assumption)
        · exact ⟨Nat.lt_succ_self _, hp⟩
      · rename_i child eq
        rw [eq] at hv
        exact push_ok src i c hp .quote child (quote_weight hv) _ (fun _ => rfl)
      · rename_i m eq
        rw [eq] at hv
        exact push_ok src i c hp (.item m.width) m.body (item_weight hv) _ (fun _ => rfl)
      · exact ⟨Nat.lt_succ_self _, hp⟩
      · exact ⟨Nat.lt_succ_self _, hp⟩
      · rename_i eq
        rw [eq] at hv
        exact literal_progress .indented src i.path c.pos _ hp hv.1 (fun _ => hv.2)
      · rename_i f eq
        rw [eq] at hv
        exact literal_progress (.fence f) src i.path c.pos _ hp hv (by simp)
      · rename_i e eq
        rw [eq] at hv
        exact literal_progress (.html e) src i.path c.pos _ hp hv (by simp)
      · exact paragraph_progress src i.path c.pos _ c.refs hp
      · exact paragraph_progress src i.path c.pos _ c.refs hp

/-- Every bounded derivation is monotone in the incoming line position.
It advances strictly whenever the current line belongs to this container,
there is a free sibling slot, and the nesting budget exceeds the non-padding
characters on that line. -/
theorem Derives.progress {src i d n c out} (der : Derives src i d n c out)
    (bound : c.pos ≤ src.size) :
    c.pos ≤ out.pos ∧ out.pos ≤ src.size ∧
      (ready src i c → 0 < n → rank src i c < d → c.pos < out.pos) := by
  induction der with
  | depthZero => exact ⟨Nat.le_refl _, bound, fun _ _ h => by omega⟩
  | noLines => exact ⟨Nat.le_refl _, bound, fun _ h _ => by omega⟩
  | @stop i d n c h =>
    have p := instruction_shape src i c
    rw [h] at p
    exact ⟨Nat.le_refl _, bound, fun r => (p r).elim⟩
  | @advance i d n c next out h _ rest =>
    have p := instruction_shape src i c
    rw [h] at p
    obtain ⟨a, b⟩ := p
    obtain ⟨u, w, _⟩ := rest b
    exact ⟨by omega, w, by intros; omega⟩
  | @push i d n c child resume body out h _ _ sub rest =>
    have p := instruction_shape src i c
    rw [h] at p
    obtain ⟨r, eq, lt, back⟩ := p
    obtain ⟨a, b, adv⟩ := sub (by omega)
    specialize back body
    obtain ⟨u, w, _⟩ := rest (by omega)
    refine ⟨by omega, w, ?_⟩
    intro _ _ budget
    have lines : child.idx < src.size := r.1
    have := adv r (by omega) (by omega)
    omega

private theorem root_ready (src : Source) (c : Cursor) (h : c.pos < src.size) :
    ready src root c := by
  exact ⟨h, rfl, by simp [root, Input.emptyItem]⟩

private theorem root_rank (s : String) (c : Cursor) (h : c.pos < (splitSource s).size) :
    rank (splitSource s) root c ≤ s.length :=
  Nat.le_trans (List.length_filter_le _ _) (splitSource_weight s c.pos h)

private theorem root_run (s : String) (n : Nat) (c : Cursor)
    (lo : c.pos ≤ (splitSource s).size) (hi : (splitSource s).size ≤ c.pos + n) :
    (run (splitSource s) root (s.length + 1) n c).pos = (splitSource s).size := by
  let src := splitSource s
  induction n generalizing c with
  | zero =>
    change c.pos = _
    omega
  | succ n ih =>
    rw [run_step]
    have p := instruction_shape (splitSource s) root c
    cases h : instruction (splitSource s) root c with
    | stop =>
      rw [h] at p
      have ge : ¬ c.pos < (splitSource s).size := fun lt => p (root_ready _ _ lt)
      exact Nat.le_antisymm lo (Nat.le_of_not_lt ge)
    | advance next =>
      rw [h] at p
      obtain ⟨a, b⟩ := p
      exact ih next b (by omega)
    | push child resume =>
      rw [h] at p
      obtain ⟨r, eq, lt, back⟩ := p
      have hpos : c.pos < (splitSource s).size := eq ▸ r.1
      have q := root_rank s c hpos
      have lines : child.idx < (splitSource s).size := r.1
      let body := run src child s.length (src.size - child.idx) (child.beginAt c.refs)
      have prog := (derives_run (splitSource s) child s.length
        ((splitSource s).size - child.idx) (child.beginAt c.refs)).progress (by omega)
      have a : (child.beginAt c.refs).pos < body.pos := prog.2.2 r (by omega) (by omega)
      have b : body.pos ≤ (splitSource s).size := prog.2.1
      specialize back body
      exact ih (resume body) (by omega) (by omega)

/-- With the exact bounds in `blocks`, the root cursor stops at the first
line after the document. This also covers empty or all-blank documents. -/
theorem block_input_consumed (s : String) :
    (run (splitSource s) root (s.length + 1) (splitSource s).size
      (root.beginAt {})).pos = (splitSource s).size :=
  root_run s _ _ (Nat.zero_le _) (by simp [Input.beginAt, root])

end CM.BlockGrammar
