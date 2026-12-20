import CM.Sync.Choices.Selection

/-!
# Executable diagnostics for the two choices

The fast path checks two tilde runs using their widths, two regular
role tests and the field grammar. It never calls the Markdown parser.
The general path shares block extraction and presence computation, but
still needs the parser's span sweep and tree construction. Packet layout
is intentionally reported independently of either choice.
-/
namespace CM.Sync.Choices

structure Report where
  layout : Bool
  roles : Bool
  tree : Bool
  deriving BEq, Repr

def Report.ok (r : Report) := r.layout && r.roles && r.tree

private def firstWidth (xs : Chars) := (xs.takeWhile (· == '~')).length

private theorem firstWidth_eq (n m : Nat) :
    firstWidth (ticks n ++ ['\n'] ++ ticks m) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold firstWidth at *
    rw [show ticks (n+1) = '~' :: ticks n by rw [ticks,List.replicate_succ]; rfl]
    simpa [List.takeWhile_cons] using ih

def runsReport (w : Word) (n m : Nat) : Report :=
  let closed := decide (n ≤ m)
  let r := if closed then Role.fenceClose else Role.codeBlock
  let t := if closed then emptyTest.run w
    else bodyTest.run w && decide ((w.map glyphs).sum = m)
  ⟨Layout.probe.run w, (roleTest r).run w, t⟩

private def fieldsMatch (ps : List Packet) (d : Surface.Document) : Bool :=
  let stream := TreeCodec.encode d
  if stream.length ≤ 32 * ps.length then
    !(ps.any Prod.fst) && decide (Layout.stream ps = stream)
  else ps.any Prod.fst

private theorem fieldsMatch_iff (ps : List Packet) (d : Surface.Document) :
    fieldsMatch ps d = true ↔ represents d ps := by
  unfold fieldsMatch represents
  dsimp only
  split
  · rw [decodePackets]
    cases e : ps.any Prod.fst with
    | true => simp
    | false =>
      simp only [Bool.not_false,Bool.true_and,decide_eq_true_eq,Bool.false_eq_true,
        if_false,TreeCodec.decode_iff]
      rfl
  · rfl

def generalReport (w : Word) (xs : Chars) : Report :=
  let s := String.mk xs
  let (bs,ds) := Whole.References.extract (normalize s)
  let keys := Surface.presence ds
  let pos := Surface.blockSpans (Surface.inlineSpans keys) s
  let d := Surface.Document.mk ds (bs.map (Surface.tree keys))
  ⟨Layout.probe.run w,decide (tags w = Role.project xs pos),fieldsMatch (payload w) d⟩

def inspect (w : Word) : Report :=
  let xs := source w
  if pairTest.run xs then
    let n := firstWidth xs
    runsReport w n (xs.length - (n+1))
  else generalReport w xs

theorem inspect_spec (w : Word) :
    (inspect w).layout = Layout.probe.run w ∧
    ((inspect w).roles = true ↔ ownership w) ∧
    ((inspect w).tree = true ↔ treeChoice w) := by
  unfold inspect
  dsimp only
  split
  · rename_i hp
    obtain ⟨n,m,hn,hm,e⟩ := (pair_iff _).mp hp
    have size : (source w).length = n+1+m := by rw [e]; simp [ticks]; omega
    have width : firstWidth (source w) = n := by rw [e,firstWidth_eq]
    rw [width,size,Nat.add_sub_cancel_left]
    have fit := pair_packed ⟨n,m,hn,hm,e⟩
    refine ⟨rfl,?_,?_⟩
    · rw [owner_iff w n m hn hm e]
      simp only [runsReport,decide_eq_true_eq]
    · rw [choice_direct fit,e,fence_parse_eq n m hn hm]
      by_cases le : n ≤ m
      · simpa only [runsReport,decide_eq_true le,if_true,if_pos le] using (empty_iff w).symm
      · simpa only [runsReport,decide_eq_false le,Bool.false_eq_true,if_false,if_neg le,
          Bool.and_eq_true,decide_eq_true_eq,body] using (body_iff w m).symm
  · refine ⟨rfl,decide_eq_true_iff,fieldsMatch_iff (payload w) (Surface.parse (String.mk (source w)))⟩

theorem inspect_iff (w : Word) : (inspect w).ok = true ↔ language w := by
  obtain ⟨l,r,t⟩ := inspect_spec w
  rw [Report.ok,Bool.and_eq_true,Bool.and_eq_true,l,r,t,decompose,and_assoc]

end CM.Sync.Choices
