import CM.PagePlan
import CM.SpanIG
import CM.Tree
import CM.Html

/-! Attribute evaluation on checked indexed derivations. The sequence
productions form a bracketed event stream. Only productions contribute
line counts, container edges, and the closing-fence signal. There is no
fallback when a derivation, attribute constraint, or inline check fails. -/
namespace CM.PageIG
open BlockGrammar

structure Event where
  kind : K
  rows : Nat
  closed : Bool
  deriving Repr

abbrev Events := List (Option Event)

def lineCount : R → Nat
  | .copy _ rhs | .pop _ _ rhs => rhs.count (t .lf)
  | .push .. => 0

def events (cert : Cert) : Events :=
  let acc : Nat × Bool × Events := cert.foldr (fun r st =>
    match r with
    | .copy .seq [] => (0,false,none :: st.2.2)
    | .copy .seq [.inl (.block k),.inl .seq] =>
      (0,false,some ⟨k,st.1,st.2.1⟩ :: st.2.2)
    | _ => (st.1 + lineCount r, st.2.1 || r == candidate .wave true ||
            r == candidate .back true,st.2.2)) (0,false,[])
  acc.2.2

/-- The end of the body is determined by the derivation. No secondary
numeric closing-delimiter scan is used. -/
def code (src : Source) (path : Path) (pos : Nat) (e : Event) (f : Fence) : Block := Id.run do
  let mut pieces := #[]
  let stop := pos + e.rows - (if e.closed then 1 else 0)
  for i in [pos+1:stop] do
    let row := view path src[i]!
    pieces := pieces.push (String.mk (row.line.strip f.indent).chars ++ "\n")
  return .code f.info (String.join pieces.toList)

def proseKind : Option Block → K
  | some (.heading n _) => .setext (n == 2)
  | none => .defn
  | _ => .text

def applyLeaf (src : Source) (input : Input) (e : Event) (l : Line)
    (op : Opening) (s : Cursor) : Option Cursor := do
  let stop := s.pos + e.rows
  guard (e.rows > 0 && stop ≤ src.size)
  let emit := fun b => Cursor.mk (s.seq.add (some b)) stop s.refs
  match e.kind, op with
  | .blank, .blank =>
    guard (e.rows == 1 && !(input.emptyItem && s.pos == input.idx + 1))
    return ⟨if s.seq.seen then {s.seq with gap := true} else s.seq, stop, s.refs⟩
  | .atx, .heading n text => return emit (.heading n text)
  | .thematic _, .thematic => return emit .thematic
  | .fence c, .fence f =>
    guard (c == tok f.tick)
    return emit (code src input.path s.pos e f)
  | .html, .html endTag =>
    let (b,j) := literal (.html endTag) src input.path s.pos l
    guard (j == stop)
    return emit b
  | .indented, .indented =>
    let (b,j) := literal .indented src input.path s.pos l
    guard (j == stop)
    return emit b
  | _, .text | _, .setext _ =>
    let (node,j,refs) := paragraph src input.path s.pos l s.refs
    guard (j == stop && e.kind == proseKind node)
    return ⟨s.seq.add node,stop,refs⟩
  | _, _ => none

abbrev Forest := List Block × Refs

def replay (src : Source) (es : Events) : Option Forest := do
  let mut input : Input := ⟨#[],0,none⟩
  let mut s := input.beginAt {}
  let mut parents : List (Input × Sequence × Option Marker) := []
  let mut finished := false
  for event in es do
    guard (!finished)
    match event with
    | none =>
      match parents with
      | [] => finished := true
      | (prev,outer,m) :: older =>
        input := prev
        parents := older
        let seq := match m with
          | none => outer.add (some (.quote s.seq.finish.reverse))
          | some mark => outer.item mark s.seq
        s := {s with seq}
    | some e =>
      guard (s.pos < src.size)
      let row := input.current src s.pos
      guard row.missing.isNone
      let op := opening row false
      match e.kind, op with
      | .quote, .quote l =>
        parents := (input,s.seq,none) :: parents
        input := ⟨input.path.push .quote, s.pos, some l⟩
        s := input.beginAt s.refs
      | .item, .item m =>
        parents := (input,s.seq,some m) :: parents
        input := ⟨input.path.push (.item m.width), s.pos, some m.body⟩
        s := input.beginAt s.refs
      | _, _ => s ← applyLeaf src input e row.line op s
  guard (finished && s.pos == src.size)
  return (s.seq.finish.reverse, s.refs)

def table : IG.Table grammar := IG.Table.hashed grammar

def execute (src : Source) (cert : Cert) : Option Forest := do
  guard (decide (cert = certificate src))
  guard (table.check cert (tape src))
  replay src (events cert)

theorem canonical {src : Source} {cert : Cert} {result : Forest}
    (h : execute src cert = some result) : cert = certificate src := by
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some.mp h
  simpa [guard] using ok

theorem execute_sound {src : Source} {cert : Cert} {result : Forest}
    (h : execute src cert = some result) :
    grammar.Generates (tape src) ∧ replay src (events cert) = some result := by
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,ok,replayed⟩ := Option.bind_eq_some.mp checked
  exact ⟨grammar.check_sound (cert := cert) (by simpa [guard, IG.Table.check_eq] using ok),replayed⟩

def gather (ps : List (α × Nat)) : List α × Nat := (ps.map Prod.fst, (ps.map Prod.snd).sum)

def resolve (refs : Refs) : Nat → Block → Option (Tree × Nat)
  | 0, _ => none
  | d+1, b => do
    match b with
    | .para text =>
      let (xs,n) ← SpanIG.parse refs text
      return (.para xs,n)
    | .heading level text =>
      let (xs,n) ← SpanIG.parse refs text
      return (.heading level xs,n)
    | .code info content => return (.code info content,0)
    | .raw s => return (.raw s,0)
    | .thematic => return (.thematic,0)
    | .quote bs =>
      let (trees,n) := gather (← bs.mapM (resolve refs d))
      return (.quote trees,n)
    | .list startNum tight items =>
      let (ts,n) := gather (← items.mapM (fun bs => do return gather (← bs.mapM (resolve refs d))))
      return (.list startNum tight ts,n)

def source (s : String) := splitSource (normalize s)

def analyze (s : String) : Option (Document × Nat × Nat) := do
  let src := source s
  let cert := certificate src
  let (bs,refs) ← execute src cert
  let (doc,n) := gather (← bs.mapM (resolve refs (s.length + 2)))
  return (doc,cert.length,n)

def parse (s : String) : Option Document := (analyze s).map Prod.fst

theorem parse_sound {s : String} {doc : Document} (h : parse s = some doc) :
    grammar.Generates (tape (source s)) := by
  unfold parse at h
  cases ha : analyze s with
  | none => simp [ha] at h
  | some z =>
    obtain ⟨_,he,_⟩ := Option.bind_eq_some.mp ha
    exact (execute_sound he).1

end CM.PageIG
