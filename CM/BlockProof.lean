import CM.Block

/-!
## Invariants of the CommonMark block productions

The bounds below concern the actual tab-aware cursors and opening
productions. They apply to arbitrary inputs, not a fixed collection of tests.
-/
namespace CM.BlockGrammar

/-- Absolute column just after the line, expanding tabs at multiples of four. -/
def endColumn (col : Nat) : Chars → Nat
  | [] => col
  | c :: cs => endColumn (col + widthAt col c) cs

private theorem spaces_end (xs : Chars) (col n : Nat) :
    endColumn col (List.replicate n ' ' ++ xs) = endColumn (col + n) xs := by
  induction n generalizing col with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, endColumn, ih]
    have h : widthAt col ' ' = 1 := rfl
    rw [h, show col + 1 + n = col + (n + 1) by omega]

private theorem strip_columns (xs : Chars) (col n : Nat) :
    col ≤ (stripColumns col n xs).col ∧ (stripColumns col n xs).col ≤ col + n ∧
    endColumn (stripColumns col n xs).col (stripColumns col n xs).chars = endColumn col xs := by
  induction xs generalizing col n with
  | nil => simp [stripColumns]
  | cons c cs ih =>
    rw [stripColumns]
    split
    · simp
    · dsimp only
      split
      · simp only [spaces_end, endColumn]
        rw [show col + n + (widthAt col c - n) = col + widthAt col c by omega]
        omega
      · specialize ih (col + widthAt col c) (n - widthAt col c)
        rw [endColumn]
        exact ⟨by omega, by omega, ih.2.2⟩

/-- Stripping padding advances by at most its budget, and conserves the
physical right margin, including the case where a tab is split. -/
theorem strip_spec (l : Line) (n : Nat) :
    l.col ≤ (l.strip n).col ∧ (l.strip n).col ≤ l.col + n ∧
    endColumn (l.strip n).col (l.strip n).chars = endColumn l.col l.chars :=
  strip_columns l.chars l.col n

private theorem bind_ok {α β : Type} {x : Option α} {f : α → Option β} {z : β}
    (h : (x >>= f) = some z) : ∃ y, f y = some z := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y, h⟩

theorem quote_progress {l child : Line} (h : quoteMarker l = some child) :
    l.col < child.col ∧ child.col ≤ l.col + 5 := by
  unfold quoteMarker at h
  obtain ⟨_, h⟩ := bind_ok h
  have e : ((l.strip 3).skip 1).strip 1 = child := Option.some.inj h
  subst child
  have h₁ := strip_spec l 3
  have h₂ := strip_spec ((l.strip 3).skip 1) 1
  simp only [Line.skip] at h₂ ⊢
  omega

theorem item_progress {l : Line} {m : Marker} (h : marker l = some m) :
    l.col < m.body.col ∧ 0 < m.width := by
  unfold marker at h
  obtain ⟨⟨delim, start, n⟩, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := bind_ok h
  let q := (l.strip 3).skip (n+1)
  let r := q.strip 5
  let gap := if r.blank || r.col - q.col > 4 then 1 else r.col - q.col
  have e : Marker.mk delim start (q.col - l.col + gap) (q.strip gap) = m := Option.some.inj h
  subst m
  have h₁ := (strip_spec l 3).1
  have h₂ := (strip_spec q gap).1
  have h₃ : q.col = (l.strip 3).col + (n+1) := rfl
  dsimp only
  omega

theorem consumeDefs_none (env : Refs) {rest : Chars} (h : refDef rest = none) :
    consumeDefs env rest = (env, rest) := by
  rw [consumeDefs]
  split
  · rfl
  · simp_all

theorem consumeDefs_some (env : Refs) {rest tail : Chars} {k : String} {t : Target}
    (h : refDef rest = some (k, t, tail)) :
    consumeDefs env rest = consumeDefs (env.insertIfNew k t) tail := by
  rw [consumeDefs]
  split
  · simp_all
  · rename_i name value xs e
    rw [h] at e
    cases e
    rfl

/-- The residual paragraph is a suffix admitting no further definition. -/
theorem definitions_maximal (env : Refs) (xs : Chars) :
    List.IsSuffix (consumeDefs env xs).2 xs ∧ refDef (consumeDefs env xs).2 = none := by
  induction env, xs using consumeDefs.induct with
  | case1 env rest h =>
    rw [consumeDefs_none env h]
    exact ⟨⟨[], rfl⟩, h⟩
  | case2 env rest key target tail h ih =>
    rw [consumeDefs_some env h]
    exact ⟨ih.1.trans (refDef_progress h).1, ih.2⟩

/-- Definition extraction preserves every prior binding. -/
theorem definitions_preserve {env : Refs} {key : String} {value : Target}
    (h : env[key]? = some value) (xs : Chars) :
    (consumeDefs env xs).1[key]? = some value := by
  induction env, xs using consumeDefs.induct with
  | case1 env rest e =>
    rw [consumeDefs_none env e]
    exact h
  | case2 env rest k v tail e ih =>
    rw [consumeDefs_some env e]
    apply ih
    rw [Std.HashMap.getElem?_insertIfNew]
    split
    · rename_i hk
      have eq : k = key := eq_of_beq hk.1
      subst k
      rw [Std.HashMap.getElem?_eq_none hk.2] at h
      contradiction
    · exact h

/-- An initially unbound label gets the destination of its first definition;
subsequent definitions in the same paragraph cannot change it. -/
theorem first_definition_wins {env : Refs} {key : String} {value : Target}
    {xs tail : Chars} (fresh : key ∉ env) (first : refDef xs = some (key, value, tail)) :
    (consumeDefs env xs).1[key]? = some value := by
  rw [consumeDefs_some env first]
  apply definitions_preserve
  simp [Std.HashMap.getElem?_insertIfNew, fresh]

/-- Big-step deduction over the small-step block instructions. Depth and
remaining sibling slots are explicit natural indices. Push has two premises,
corresponding to a child derivation and a continuation derivation. -/
inductive Derives (src : Source) : Input → Nat → Nat → Cursor → Cursor → Prop where
  | depthZero {i n c} : Derives src i 0 n c c
  | noLines {i d c} : Derives src i (d+1) 0 c c
  | stop {i d n c} (h : instruction src i c = .stop) :
      Derives src i (d+1) (n+1) c c
  | advance {i d n c next out} (h : instruction src i c = .advance next)
      (rest : Derives src i (d+1) n next out) : Derives src i (d+1) (n+1) c out
  | push {i d n c child resume body out} (h : instruction src i c = .push child resume)
      (sub : Derives src child d (src.size - child.idx) (child.beginAt c.refs) body)
      (rest : Derives src i (d+1) n (resume body) out) :
      Derives src i (d+1) (n+1) c out

theorem run_step (src : Source) (i : Input) (d n : Nat) (c : Cursor) :
    run src i (d+1) (n+1) c =
      match instruction src i c with
      | .stop => c
      | .advance next => run src i (d+1) n next
      | .push child resume =>
        run src i (d+1) n (resume
          (run src child d (src.size - child.idx) (child.beginAt c.refs))) := by
  rw [run, drive]
  cases instruction src i c <;> rfl

theorem Derives.sound {src i d n c out} (h : Derives src i d n c out) :
    run src i d n c = out := by
  induction h with
  | depthZero => rfl
  | noLines => rfl
  | stop h => rw [run_step, h]
  | advance h _ ih => rw [run_step, h]; exact ih
  | push h _ _ sub rest =>
    rw [run_step, h]
    dsimp only
    rw [sub]
    exact rest

theorem derives_run (src : Source) (i : Input) (d n : Nat) (c : Cursor) :
    Derives src i d n c (run src i d n c) := by
  induction d generalizing i n c with
  | zero => exact .depthZero
  | succ d ih =>
    induction n generalizing c with
    | zero => exact .noLines
    | succ n ih' =>
      rw [run_step]
      cases h : instruction src i c with
      | stop => exact .stop h
      | advance next => exact .advance h (ih' next)
      | push child resume => exact .push h (ih _ _ _) (ih' _)

theorem derives_iff {src i d n c out} :
    Derives src i d n c out ↔ run src i d n c = out := by
  refine ⟨Derives.sound, ?_⟩
  rintro rfl
  exact derives_run src i d n c

def root : Input := ⟨#[], 0, none⟩

/-- Judgment of normalized source against a forest of blocks and its global
table of references. The environment starts empty. -/
inductive Blocks (src : String) : List Block → Refs → Prop where
  | intro {out : Cursor}
      (h : Derives (splitSource src) root (src.length + 1) (splitSource src).size
        (root.beginAt {}) out) :
      Blocks src out.seq.finish.reverse out.refs

theorem blocks_iff {src : String} {bs : List Block} {refs : Refs} :
    Blocks src bs refs ↔ CM.blocks src = (bs, refs) := by
  let out := run (splitSource src) root (src.length + 1) (splitSource src).size (root.beginAt {})
  change Blocks src bs refs ↔ (out.seq.finish.reverse, out.refs) = (bs, refs)
  constructor
  · rintro ⟨h⟩
    have eq : out = _ := h.sound
    rw [eq]
  · intro h
    cases h
    exact .intro (derives_run _ _ _ _ _)

/-! Reference monotonicity. The invariant below accounts both for normal
paragraph completion and for the early return taken by a setext heading.
The product reflects the loop state elaborated by Lean's do notation. -/

private theorem range_invariant {α β : Type} {r : Std.Range} {init : α}
    {step : Nat → α → Id (ForInStep α)} {finish : α → Id β} {P : β → Prop}
    (inv : α → Prop) (h : inv init)
    (hi : ∀ i a, inv a → inv (step i a).value)
    (ho : ∀ a, inv a → P (finish a)) :
    P (Id.run (forIn r init step >>= finish)) := by
  rw [Std.Range.forIn_eq_forIn_range']
  apply ho
  generalize List.range' _ _ _ = xs
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact h
  | cons i is ih =>
    rw [List.forIn_cons, Id.bind_eq]
    have hh := hi i init h
    cases e : step i init with
    | done a => rw [e] at hh; exact hh
    | yield a => rw [e] at hh; exact ih hh

private abbrev PState := MProd (Option (Option Block × Nat × Refs))
  (MProd Refs (MProd (Array String) Nat))

private def refInvariant (k : String) (v : Target) (st : PState) : Prop :=
  st.snd.fst[k]? = some v ∧ ∀ x, st.fst = some x → x.2.2[k]? = some v

theorem paragraph_preserves {k : String} {v : Target} (src : Source) (path : Path)
    (pos : Nat) (first : Line) (env : Refs) (h : env[k]? = some v) :
    (paragraph src path pos first env).2.2[k]? = some v := by
  unfold paragraph
  apply range_invariant (P := fun res : Option Block × Nat × Refs => res.2.2[k]? = some v)
    (refInvariant k v)
  · exact ⟨h, by simp⟩
  · intro i a ha
    simp only [Id.bind_eq, Id.pure_eq]
    split
    · have keep (text : String) : (definitions a.snd.fst text).1[k]? = some v :=
        definitions_preserve ha.1 text.toList
      split
      · refine ⟨ha.1, ?_⟩
        intro x e
        cases e
        exact keep _
      · exact ⟨keep _, by simp⟩
    · exact ⟨ha.1, by simp⟩
    · exact ⟨ha.1, by simp⟩
  · intro a ha
    simp only [Id.bind_eq, Id.pure_eq]
    split
    · exact definitions_preserve ha.1 _
    · exact ha.2 _ (by assumption)

private def keeps (k : String) (v : Target) : Instruction → Prop
  | .stop => True
  | .advance next => next.refs[k]? = some v
  | .push _ resume => ∀ body, body.refs[k]? = some v → (resume body).refs[k]? = some v

private theorem instruction_keeps {k : String} {v : Target} (src : Source) (input : Input)
    (c : Cursor) (h : c.refs[k]? = some v) : keeps k v (instruction src input c) := by
  unfold instruction
  split
  · trivial
  · dsimp only
    split
    · trivial
    · split
      · split
        · trivial
        · exact h
      · exact fun _ entry => entry
      · exact fun _ entry => entry
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact paragraph_preserves src input.path c.pos _ _ h
      · exact paragraph_preserves src input.path c.pos _ _ h

/-- Once a label has a value it retains it through every subsequent sibling
and every nested quote or list, even across early exits from a paragraph. -/
theorem Derives.preserves {src i d n c out} (der : Derives src i d n c out)
    {k : String} {v : Target} (entry : c.refs[k]? = some v) : out.refs[k]? = some v := by
  induction der with
  | depthZero | noLines | stop => exact entry
  | @advance input _ _ cursor _ _ h _ rest =>
    have keep := instruction_keeps src input cursor entry
    rw [h] at keep
    exact rest keep
  | @push input _ _ cursor _ _ _ _ h _ _ sub rest =>
    have keep := instruction_keeps src input cursor entry
    rw [h] at keep
    exact rest (keep _ (sub entry))

theorem run_preserves (src : Source) (i : Input) (d n : Nat) (c : Cursor)
    {k : String} {v : Target} (entry : c.refs[k]? = some v) :
    (run src i d n c).refs[k]? = some v :=
  (derives_run src i d n c).preserves entry

end CM.BlockGrammar
