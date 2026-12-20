import CM.Surface.Annotation

/-!
# One local role per Unicode scalar

A sweep of the source intervals in preorder exposes the innermost owner.
The roles are finite. Nesting depths, reference values and unbounded fence
widths are only temporary data of the sweep, never symbols of the alphabet.
The length theorem does not assume that the span finder is correct.
-/
namespace CM.Sync
open Surface

inductive Role where
  | plain | text | stray | escape | entity | softBreak | hardBreak
  | emphOpen | emphClose | strongOpen | strongClose
  | codeOpen | codeText | codeClose
  | linkOpen | linkClose | imageBang | autoOpen | autoClose
  | targetOpen | target | targetClose
  | refOpen | refClose | keyOpen | keyText | keyClose
  | definition | heading | thematic | quote | bullet | ordered | html
  | fenceOpen | fenceInfo | codeBlock | fenceClose
  deriving Repr, DecidableEq, Inhabited

def allRoles : List Role := [
  .plain,.text,.stray,.escape,.entity,.softBreak,.hardBreak,
  .emphOpen,.emphClose,.strongOpen,.strongClose,
  .codeOpen,.codeText,.codeClose,
  .linkOpen,.linkClose,.imageBang,.autoOpen,.autoClose,
  .targetOpen,.target,.targetClose,
  .refOpen,.refClose,.keyOpen,.keyText,.keyClose,
  .definition,.heading,.thematic,.quote,.bullet,.ordered,.html,
  .fenceOpen,.fenceInfo,.codeBlock,.fenceClose ]

theorem mem_roles (r : Role) : r ∈ allRoles := by cases r <;> decide

namespace Role
open BlockGrammar

def eol (c : Char) := c == '\n' || c == '\r'

/-- Necessary local constraints, even if the supplied spans do not come
from a parse. Roles determined only by span offsets are unrestricted. -/
def allowed (c : Char) : Role → Bool
  | .heading => c == '#' || c == '-' || c == '='
  | .thematic => !(space c || eol c)
  | .quote => c == '>'
  | .ordered => c.isDigit || c == '.' || c == ')'
  | .bullet => c == '*' || c == '+' || c == '-'
  | .linkClose | .refClose => c == ']'
  | .fenceClose => c == '~' || c == '`'
  | _ => true

structure FencePos where
  first : Nat
  width : Nat
  infoEnd : Nat
  last : Nat
  deriving Inhabited

/-- Drop at most one terminating CRLF, CR or LF. The closing candidate
must be on a different physical line from the opening delimiter. -/
def lastLine (a : Array Char) (lo hi : Nat) : Nat × Nat := Id.run do
  let mut j := min hi a.size
  if j > lo && a[j-1]? == some '\n' then j := j-1
  if j > lo && a[j-1]? == some '\r' then j := j-1
  let stop := j
  for _ in [lo:stop] do
    if eol a[j-1]! then break
    j := j-1
  return (j,stop)

/-- Use the same column, tab and container tests as the block grammar.
Only the first and last physical line of a code block need inspecting. -/
def fencePos (a : Array Char) (cs : Chars) (col : Nat) (span : Span)
    (revPath : List Frame) : Option FencePos := do
  let line := cs.takeWhile (!eol ·)
  let .fence f := opening ⟨⟨line,col⟩,none⟩ false | none
  let first := span.start + line.length - ((Line.mk line col).strip 3).chars.length
  let (j,stop) := lastLine a span.start span.stop
  let final := view revPath.reverse.toArray (a.extract j stop).toList
  let last := if j > span.start && final.missing.isNone && f.closes final.line then
      stop - (final.line.strip 3).chars.length
    else span.stop
  return ⟨first,f.width,span.start + line.length,last⟩

@[inline] def FencePos.atScalar (f : FencePos) (c : Char) (i : Nat) : Role :=
  if i < f.first then .plain
  else if i < f.first+f.width then .fenceOpen
  else if i < f.infoEnd then .fenceInfo
  else if i ≥ f.last && (c == '~' || c == '`') then .fenceClose
  else .codeBlock

/-- Literal roles impose no restriction on the source character. This
proof is erased at runtime and covers both plain and decoded text. -/
private abbrev Literal := {r : Role // ∀ c, allowed c r = true}

private structure Owner where
  span : Span
  path : List Frame
  quotes : Nat
  run : Nat := 0
  literal : Literal := ⟨.text, fun _ => rfl⟩
  fence : Option FencePos := none
  /-- The first exposed right bracket ends the label. Everything after
  it belongs to the destination or reference key. -/
  afterLabel : Option Nat := none

/-- A decoded asterisk may have come from a backslash or an entity. Use
the lexical rules and require that the match fills the entire text span. -/
private def literalRole (s : Span) (cs : Chars) : Literal :=
  let fallback : Literal :=
    if s.kind == .stray then ⟨.stray, fun _ => rfl⟩ else ⟨.text, fun _ => rfl⟩
  match cs with
  | '\\' :: c :: _ =>
    if asciiPunct c && s.start+2 == s.stop then ⟨.escape, fun _ => rfl⟩ else fallback
  | '&' :: rest =>
    if (derive entityRules rest).any (fun (_,n) => s.start+n+1 == s.stop) then
      ⟨.entity, fun _ => rfl⟩
    else fallback
  | _ => fallback

private def owner (a : Array Char) (col : Nat) (cs : Chars) (s : Span)
    (stack : List Owner) : Owner :=
  let path := (stack.head?.map (·.path)).getD []
  let quotes := (stack.head?.map (·.quotes)).getD 0
  let here : Owner := { span := s, path, quotes }
  match s.kind with
  | .quote => { here with path := .quote :: path, quotes := quotes+1 }
  | .item =>
    -- Three indent spaces, nine digits, one delimiter, five columns of padding
    -- and one lookahead character suffice to determine the marker width.
    let line := (cs.take 19).takeWhile (!eol ·)
    let width := ((marker ⟨line,col⟩).map (·.width)).getD 1
    { here with path := .item width :: path }
  | .codeBlock => { here with fence := fencePos a cs col s path }
  | .text | .stray => { here with literal := literalRole s cs }
  | .code => { here with run := (cs.takeWhile (· == '`')).length }
  | _ => here

private def enter (a : Array Char) (i col : Nat) (cs : Chars) :
    List Span → List Owner → List Span × List Owner
  | [], stack => ([],stack)
  | p::ps, stack =>
    if i < p.start then (p::ps,stack)
    else if p.stop ≤ i then enter a i col cs ps stack
    else enter a i col cs ps (owner a col cs p stack :: stack)

private def bracket (a : Array Char) (i : Nat) (c : Char) (o : Owner)
    (image ref : Bool) : Role :=
  let start := o.span.start
  let stop := o.span.stop
  if !image && a[start]? == some '<' then
    if i == start then .autoOpen else if i+1 == stop then .autoClose else .text
  else if i == start && image then .imageBang
  else if i == start + (if image then 1 else 0) then
    if ref then .refOpen else .linkOpen
  else match o.afterLabel with
    | none =>
      if c == ']' then (if ref then .refClose else .linkClose) else .plain
    | some pos =>
      if ref then
        if i == pos then .keyOpen else if i+1 == stop then .keyClose else .keyText
      else
        if i == pos then .targetOpen else if i+1 == stop then .targetClose else .target

private def classify (a : Array Char) (i : Nat) (c : Char) (o : Owner) : Role :=
  let s := o.span
  match s.kind with
  | .definition => .definition
  | .para | .orderedList | .bulletList => .plain
  | .heading => if c == '#' || c == '-' || c == '=' then .heading else .plain
  | .thematic => if space c || eol c then .plain else .thematic
  | .quote => if c == '>' then .quote else .plain
  | .item =>
    if c.isDigit || c == '.' || c == ')' then .ordered
    else if c == '*' || c == '+' || c == '-' then .bullet else .plain
  | .htmlBlock | .raw => .html
  | .text | .stray => o.literal.val
  | .softBreak => .softBreak
  | .hardBreak => .hardBreak
  | .emph =>
    if i == s.start then .emphOpen else if i+1 == s.stop then .emphClose else .plain
  | .strong =>
    if i < s.start+2 then .strongOpen else if i+2 ≥ s.stop then .strongClose else .plain
  | .link => bracket a i c o false false
  | .image => bracket a i c o true false
  | .reference => bracket a i c o false true
  | .refImage => bracket a i c o true true
  | .code =>
    if i < s.start+o.run then .codeOpen
    else if i+o.run ≥ s.stop then .codeClose else .codeText
  | .codeBlock =>
    match o.fence with
    | none => .codeBlock
    | some f => f.atScalar c i

private theorem bracket_allowed (a : Array Char) (i : Nat) (c : Char)
    (o : Owner) (image ref : Bool) : allowed c (bracket a i c o image ref) = true := by
  unfold bracket
  dsimp only
  repeat' first | rfl | assumption | split

private theorem classify_allowed (a : Array Char) (i : Nat) (c : Char)
    (o : Owner) : allowed c (classify a i c o) = true := by
  unfold classify
  dsimp only
  split <;> first
    | rfl
    | exact o.literal.property c
    | apply bracket_allowed
    | repeat' first | rfl | assumption | split
  all_goals try unfold FencePos.atScalar; repeat' first | rfl | split
  all_goals simp_all [allowed]

private structure State where
  wait : List Span
  active : List Owner := []
  col : Nat := 0
  prefixQuotes : Option Nat := some 0

private def step (a : Array Char) (i : Nat) (c : Char) (cs : Chars)
    (s : State) : Role × State :=
  let keep := s.active.dropWhile (fun p => p.span.stop ≤ i)
  let (wait,active) := enter a i s.col (c::cs) s.wait keep
  let r := match active with
    | [] => Role.plain
    | o::_ =>
      if c == '>' && s.prefixQuotes.any (· < o.quotes) then .quote
      else classify a i c o
  let updated := match active with
    | o::os => if r == .linkClose || r == .refClose then
                   {o with afterLabel := some (i+1)} :: os
               else active
    | [] => []
  let seen := if eol c then some 0
    else if r == .quote then s.prefixQuotes.map (·+1)
    else if space c then s.prefixQuotes else none
  let col := if eol c then 0 else s.col + widthAt s.col c
  (r,⟨wait,updated,col,seen⟩)

private theorem step_allowed (a : Array Char) (i : Nat) (c : Char) (cs : Chars) (s : State) :
    allowed c (step a i c cs s).1 = true := by
  simp only [step]
  split
  · rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact h.1
    · apply classify_allowed

private def walk (a : Array Char) : Chars → Nat → State → List Role → List Role
  | [], _, _, acc => acc.reverse
  | c::cs, i, s, acc =>
    let p := step a i c cs s
    walk a cs (i+1) p.2 (p.1::acc)

private theorem walk_length (a : Array Char) (cs : Chars) (i : Nat) (s : State)
    (acc : List Role) : (walk a cs i s acc).length = cs.length + acc.length := by
  induction cs generalizing i s acc with
  | nil => simp [walk]
  | cons c cs ih => rw [walk,ih,List.length_cons,List.length_cons]; omega

private theorem walk_allowed (a : Array Char) (cs : Chars) (i : Nat) (s : State) :
    ∃ rs, (cs.zip rs).all (fun p => allowed p.1 p.2) = true ∧
      ∀ acc, walk a cs i s acc = acc.reverse ++ rs := by
  induction cs generalizing i s with
  | nil => exact ⟨[],rfl,fun _ => (List.append_nil _).symm⟩
  | cons c cs ih =>
    obtain ⟨rs,h,hw⟩ := ih (i+1) (step a i c cs s).2
    refine ⟨(step a i c cs s).1 :: rs,?_,?_⟩
    · simp [step_allowed,h]
    · intro acc
      rw [walk,hw,List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Merge two preorder streams, retaining enclosing nodes before definitions
that start at the same scalar. Each span enters and leaves the stack once. -/
def project (xs : Chars) (pos : Positions) : List Role :=
  walk xs.toArray xs 0 {wait := pos.2.merge pos.1 (fun x y => x.start ≤ y.start)} []

theorem project_length (xs : Chars) (pos : Positions) :
    (project xs pos).length = xs.length := by
  rw [project,walk_length,List.length_nil,Nat.add_zero]

theorem project_allowed (xs : Chars) (pos : Positions) :
    (xs.zip (project xs pos)).all (fun p => allowed p.1 p.2) = true := by
  obtain ⟨rs,h,hw⟩ := walk_allowed xs.toArray xs 0
    {wait := pos.2.merge pos.1 (fun x y => x.start ≤ y.start)}
  rw [project,hw,List.reverse_nil,List.nil_append]
  exact h

private def fenceOwner (f : FencePos) (stop : Nat) : Owner :=
  {span := ⟨.codeBlock,0,stop⟩, path := [], quotes := 0, fence := some f}

private theorem walk_fence (a : Array Char) (f : FencePos) (stop : Nat)
    (cs : Chars) (i : Nat) (s : State) (acc : List Role) (bound : i + cs.length ≤ stop)
    (ready : cs ≠ [] → enter a i s.col cs s.wait
      (s.active.dropWhile (fun p => p.span.stop ≤ i)) = ([],[fenceOwner f stop])) :
    walk a cs i s acc = acc.reverse ++ (cs.zipIdx i).map (fun p => f.atScalar p.1 p.2) := by
  induction cs generalizing i s acc with
  | nil => simp [walk]
  | cons c cs ih =>
    have noQuote : s.prefixQuotes.any (· < 0) = false := by cases s.prefixQuotes <;> simp
    have noUpdate : (f.atScalar c i == .linkClose || f.atScalar c i == .refClose) = false := by
      unfold FencePos.atScalar
      repeat' first | rfl | split
    rw [walk]
    have head := ready (by simp)
    simp only [step,head,fenceOwner,noQuote,Bool.and_false,Bool.false_eq_true,↓reduceIte,
      classify,noUpdate]
    rw [ih _ _ _ (by simp at bound; omega)]
    · simp
    · intro h
      have hcs := List.length_pos_iff.mpr h
      simp only [List.length_cons] at bound
      simp [List.dropWhile_cons,show ¬stop ≤ i+1 by omega,enter,fenceOwner]

/-- A single top-level fenced block has no nested inline spans. Once
the two physical lines of markers have been located, the complete sweep
therefore reduces to the same test at each scalar index. -/
theorem project_fence (xs : Chars) (f : FencePos)
    (h : fencePos xs.toArray xs 0 ⟨.codeBlock,0,xs.length⟩ [] = some f) :
    project xs ([],[⟨.codeBlock,0,xs.length⟩]) =
      (xs.zipIdx).map (fun p => f.atScalar p.1 p.2) := by
  unfold project
  rw [walk_fence _ f xs.length _ _ _ _ (by simp)]
  · rfl
  · intro ne
    have pos := List.length_pos_iff.mpr ne
    simp [enter,owner,h,fenceOwner,ne]

end Role

def roles (s : String) (d : Surface.Document) : List Role :=
  Role.project s.toList (Surface.positions s d)

theorem roles_length (s : String) (d : Surface.Document) :
    (roles s d).length = s.toList.length :=
  Role.project_length _ _

theorem roles_allowed (s : String) (d : Surface.Document) :
    (s.toList.zip (roles s d)).all (fun a => Role.allowed a.1 a.2) = true :=
  Role.project_allowed _ _

end CM.Sync
