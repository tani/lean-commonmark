import CM.DSL

/-! Debug output from the ordered grammar. Both path projections below are
proved to compute exactly the uninstrumented states. -/
namespace CM.Trace

abbrev Events := List String

private def names {I O : Type} (title : String) (rs : List (Rule I O)) : Events :=
  title :: rs.map (fun r => "  " ++ r.name)

def inventory : String := String.intercalate "\n" <|
  names "Container" BlockGrammar.containerRules ++
  names "List marker" BlockGrammar.markerRules ++
  names "Block opening" BlockGrammar.openingRules ++
  names "HTML block" BlockGrammar.htmlRules ++
  names "Literal continuation" BlockGrammar.literalRules ++
  names "Inline" InlineGrammar.productions ++
  names "Link" InlineGrammar.linkRules ++
  names "Emphasis" InlineGrammar.pairRules ++
  names "HTML" Lex.htmlRules ++
  names "Entity" entityRules

open BlockGrammar

def lineName (src : Source) (input : Input) (c : Cursor) : String :=
  let v := input.current src c.pos
  let l := v.line.strip 4
  let ruleName := (fire openingRules ⟨v, l.chars, l.col - v.line.col, false⟩).map Prod.fst
  let indent := String.mk (List.replicate (input.path.size * 2) ' ')
  indent ++ s!"L{c.pos+1}  {ruleName.getD "Paragraph"}"

def walk (src : Source) (i : Input) : Nat → Nat → Cursor → Cursor × Events
  | 0, _, c => (c, [])
  | _+1, 0, c => (c, [])
  | d+1, n+1, c =>
    match instruction src i c with
    | .stop => (c, [])
    | .advance next =>
      let (r, tail) := walk src i (d+1) n next
      (r, lineName src i c :: tail)
    | .push child resume =>
      let (body, children) := walk src child d (src.size - child.idx) (child.beginAt c.refs)
      let (r, tail) := walk src i (d+1) n (resume body)
      (r, lineName src i c :: (children ++ tail))

theorem erase_walk (src : Source) (i : Input) (d n : Nat) (c : Cursor) :
    (walk src i d n c).1 = run src i d n c := by
  induction d generalizing i n c with
  | zero => rw [walk]; rfl
  | succ d ih =>
    induction n generalizing c with
    | zero => rw [walk]; rfl
    | succ n rest =>
      rw [walk, run_step]
      cases instruction src i c with
      | stop => rfl
      | advance next => exact rest next
      | push child resume =>
        dsimp only
        rw [ih, rest]

open InlineGrammar

def scanLog : Nat → State → State × Events
  | 0, s => (s, [])
  | n+1, s =>
    match fire productions s with
    | none => (s, [])
    | some (label, next) =>
      let (r, tail) := scanLog n next
      let tok := String.mk (s.rest.take (s.rest.length - next.rest.length))
      (r, s!"  {label}    {repr tok}" :: tail)

theorem erase_scan (n : Nat) (s : State) : (scanLog n s).1 = scan n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [scanLog, scan, ← fire_sound]
    cases fire productions s with
    | none => rfl
    | some pair => exact ih pair.2

def explain (s : String) : String :=
  let normalized := normalize s
  let src := splitSource normalized
  let (c, ev) := walk src root (normalized.length+1) src.size (root.beginAt {})
  let bs := c.seq.finish.reverse
  let spans := leaves bs
  let actions := spans.flatMap fun text =>
    ("Span " ++ reprStr text) ::
      (scanLog text.length {refs := c.refs, rest := text.toList}).2
  let entries := (c.refs.toList.map (fun (k,t) => reprStr (k,t))).mergeSort
  String.intercalate "\n" (["Blocks"] ++ ev ++ ["Definitions"] ++ entries ++
    ["Inlines"] ++ actions ++ ["AST", reprStr (parse s)])
where
  leaves (bs : List Block) : List String := bs.flatMap fun b => match _e : b with
    | .para text | .heading _ text => [text]
    | .quote inner => leaves inner
    | .list _ _ items => items.flatMap leaves
    | _ => []
  termination_by sizeOf bs
  decreasing_by
    all_goals simp_wf
    · rename_i h; have := List.sizeOf_lt_of_mem h; subst b; simp at this; omega
    · rename_i h₁ _ _ _ h₂; have := List.sizeOf_lt_of_mem h₁; have := List.sizeOf_lt_of_mem h₂; subst b; simp at *; omega

end CM.Trace
