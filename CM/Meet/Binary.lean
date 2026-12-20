import CM.Meet.Runs
import CM.Sync.Choices.Fence
import CM.Sync.Choices.Select
import CM.Whole.Filter

/-!
# Comparing source and packet contents on binary literals

The source is a three-tilde opening line followed by a nonempty binary
word and no final LF. The block grammar adds an implicit LF. All tests
are on the original synchronized word, including the contents of every
packet and its exact layout.
-/
namespace CM.Meet.Binary
open Sync IG

def binary (u : Chars) : Prop := ∀ c ∈ u, c = 'a' ∨ c = 'b'

def raw (u : Chars) : Chars := ['~','~','~','\n'] ++ u

def doc (u : Chars) : Surface.Document := ⟨[],[.code "" (String.mk (u ++ ['\n']))]⟩

def domain (w : Word) : Prop := ∃ u, u ≠ [] ∧ binary u ∧ source w = raw u

section Parser
open BlockGrammar Whole.References
variable {u : Chars}

private theorem tail {c : Char} (h : binary (c :: u)) : binary u :=
  fun b m => h b (List.mem_cons_of_mem _ m)

private theorem feed (h : binary u) (line : Chars) (src : Source) :
    splitLines u line src = splitLines [] (u.reverse ++ line) src := by
  induction u generalizing line with
  | nil => rfl
  | cons c u ih =>
    have b := ih (tail h)
    rcases h c List.mem_cons_self with rfl|rfl <;>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,← b] <;> rfl

private theorem input (ne : u ≠ []) (h : binary u) :
    splitSource (normalize (String.mk (raw u))) = #[ticks 3,u] := by
  have clean : ∀ c ∈ raw u, c ≠ '\r' ∧ c ≠ '\x00' := by
    intro c hc
    simp only [raw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with (rfl|rfl|rfl|rfl)|hc
    all_goals first | decide | rcases h c hc with rfl | rfl <;> decide
  rw [normalize_clean clean]
  change splitLines u [] #[ticks 3] = _
  rw [feed h,splitLines]
  simp [ne]

private theorem literal_eq (ne : u ≠ []) (h : binary u) :
    BlockGrammar.literal (.fence (fHeader 3)) #[ticks 3,u] #[] 0 (fLine 3) =
      (.code "" (String.mk (u ++ ['\n'])),2) := by
  let b := literalBody (.fence (fHeader 3)) #[ticks 3,u] #[] 0 (fLine 3)
  change (Block.code (fHeader 3).info (String.join (b 1 1 #[]).1.toList), (b 1 1 #[]).2) = _
  have no : (fHeader 3).closes ⟨(#[ticks 3,u] : Source)[1]!,0⟩ = false := by
    cases u with
    | nil => contradiction
    | cons c u => rcases h c List.mem_cons_self with rfl|rfl <;> rfl
  have ht : "".trim = "" := by
    simp (config := {decide := true}) [String.trim,String.toSubstring,Substring.trim,
      Substring.takeWhileAux,Substring.takeRightWhileAux,Substring.toString,String.extract]
  have info : (fHeader 3).info = "" := by simp [fHeader,ht]
  unfold b
  rw [literal_step 3 _ 0 0,no,info]
  rfl

private theorem dispatch_eq (ne : u ≠ []) (h : binary u) :
    dispatch #[ticks 3,u] root ⟨{},0,[]⟩ =
      .advance ⟨({} : Sequence).add (some (.code "" (String.mk (u ++ ['\n'])))),2,[]⟩ := by
  have v : root.current #[ticks 3,u] 0 = ⟨fLine 3, none⟩ := by rfl
  simp only [dispatch,show #[ticks 3,u].size = 2 from rfl,
    show ¬ (0 ≥ 2) by decide,Option.isSome_none,Bool.false_eq_true,↓reduceIte,v,
    fence_opens 3 (by decide),emit,show root.path = #[] from rfl,literal_eq ne h]

theorem parse (ne : u ≠ []) (h : binary u) : Surface.parse (String.mk (raw u)) = doc u := by
  have e := dispatch_eq ne h
  have stop (seq : Sequence) :
      dispatch #[ticks 3,u] root ⟨seq,2,[]⟩ = .stop := by rfl
  unfold root at e stop
  simp only [Surface.parse,extract,input ne h,show #[ticks 3,u].size = 2 from rfl,walk,siblings,e,stop]
  change Surface.build [.code "" (String.mk (u ++ ['\n']))] [] = _
  simp [Surface.build,Surface.tree,doc]

open Surface.Physical

private abbrev Acc := MProd (Array Nat) (MProd Bool Nat)

private theorem scan (h : binary u) (p : Nat)
    (step : Char → Acc → Id (ForInStep Acc))
    (ha : ∀ i, step 'a' ⟨#[0,4],false,i⟩ = .yield ⟨#[0,4],false,i+1⟩)
    (hb : ∀ i, step 'b' ⟨#[0,4],false,i⟩ = .yield ⟨#[0,4],false,i+1⟩) :
    forIn u ⟨#[0,4],false,p⟩ step = ⟨#[0,4],false,p+u.length⟩ := by
  induction u generalizing p with
  | nil => rfl
  | cons c u ih =>
    have b := ih (tail h) (p+1)
    rcases h c List.mem_cons_self with rfl|rfl <;>
      simp only [List.forIn_cons,Id.bind_eq,ha,hb,b,List.length_cons,
        show p+1+u.length = p+(u.length+1) by omega]

private theorem file (ne : u ≠ []) (h : binary u) :
    index (String.mk (raw u)) = ⟨#[ticks 3,u],#[0,4,4+u.length]⟩ := by
  simp only [index,input ne h,show (String.mk (raw u)).toList = raw u from rfl]
  simp only [raw,
    List.cons_append,List.nil_append,List.forIn_cons,Id.bind_eq,Id.pure_eq,
    Bool.false_and,Bool.false_or,Bool.true_or,Bool.and_false,Bool.false_eq_true,↓reduceIte,beq_self_eq_true,
    show ('~' == '\r') = false from rfl,show ('~' == '\n') = false from rfl,
    show ('\n' == '\r') = false from rfl]
  rw [show (#[0] : Array Nat).push (0+1+1+1+1) = #[0,4] by rfl,scan h _ _ (by intro i; rfl) (by intro i; rfl)]
  rfl

private theorem positions (ne : u ≠ []) (h : binary u) (d : Surface.Document) :
    Surface.positions (String.mk (raw u)) d = ([],[⟨.codeBlock,0,(raw u).length⟩]) := by
  have v : root.current #[ticks 3,u] 0 = ⟨fLine 3, none⟩ := by rfl
  have e := dispatch_eq ne h
  unfold root at v e
  simp only [Surface.positions,Surface.blockSpans,file ne h,Surface.Physical.walk,
    Std.Range.forIn_eq_forIn_range',
    show #[ticks 3,u].size = 2 from rfl,
    show List.range' 0 ([0:2] : Std.Range).size 1 = [0,1] by decide,
    List.forIn_cons,Id.bind_eq,Id.pure_eq,e,v,fence_opens 3 (by decide)]
  rw [show (raw u).length = 4 + u.length by simp [raw]; omega]
  rfl

private def marks (j : Nat) : Role.FencePos := ⟨0,3,3,j⟩

private theorem locate (u : Chars) :
    ∃ j, Role.fencePos (raw u).toArray (raw u) 0 ⟨.codeBlock,0,(raw u).length⟩ [] =
      some (marks j) := by
  have first : ((raw u).takeWhile fun c => !Role.eol c) = ticks 3 := rfl
  simp only [Role.fencePos,first,show Line.mk (ticks 3) 0 = fLine 3 from rfl,
    fence_opens 3 (by decide)]
  exact ⟨_,rfl⟩

def expected (n : Nat) :=
  [Role.fenceOpen,.fenceOpen,.fenceOpen,.codeBlock] ++ List.replicate n .codeBlock

theorem roles_eq (ne : u ≠ []) (h : binary u) (d : Surface.Document) :
    roles (String.mk (raw u)) d = expected u.length := by
  obtain ⟨j,loc⟩ := locate u
  have body (i : Nat) (lo : 4 ≤ i) :
      (u.zipIdx i).map (fun p => (marks j).atScalar p.1 p.2) =
        List.replicate u.length .codeBlock := by
    have len : (u.zipIdx i).length = u.length := by simp
    refine Eq.trans ?_ (congrArg (fun n => List.replicate n Role.codeBlock) len)
    apply List.map_eq_replicate_iff.mpr
    rintro ⟨c,k⟩ m
    obtain ⟨low,_,e⟩ := List.mem_zipIdx m
    have mc : c ∈ u := by rw [e]; exact List.getElem_mem _
    rcases h c mc with rfl|rfl <;>
      simp [marks,Role.FencePos.atScalar,show ¬ k < 3 by omega]
  rw [roles,positions ne h,show (String.mk (raw u)).toList = raw u from rfl,
    Role.project_fence _ _ loc]
  unfold raw
  rw [List.zipIdx_append,List.map_append,body _ (by decide)]
  simp [marks,Role.FencePos.atScalar,expected,List.zipIdx]
end Parser

open TreeCodec

private def head : Tape := [.tag .doc,.edge (true,.codeBlock),.tag .code,.tag .stop]
private def last : Tape := [.glyph '\n',.tag .stop,.edge (false,.codeBlock),.tag .treesEnd]

theorem encoded (u : Chars) :
    encode (doc u) = head ++ (u.map Symbol.glyph ++ last) := by
  simp [doc,encode,definitions,TreeCodec.blocks,TreeCodec.block,blockKind,TreeCodec.string,head,last]

private theorem fits {u : Chars} (ne : u ≠ []) (h : binary u) : Packed (raw u) := by
  rw [Packed,Fits,parse ne h,encoded]
  simp [raw,head,last]
  omega

private def bit (c : Char) := c == 'a' || c == 'b'

private def glyph : Symbol → Option Char
  | .glyph c => if bit c then some c else none
  | _ => none

/-- The two morphisms into the free monoid of binary words. -/
def inputBits (a : Letter) : Chars := if bit a.1 then [a.1] else []
def packetBits (a : Letter) : Chars := a.2.2.2.data.filterMap glyph

theorem input_eq {u : Chars} {w : Word} (h : binary u) (e : source w = raw u) :
    w.flatMap inputBits = u := by
  have aux (xs : Word) : xs.flatMap inputBits = (source xs).filter bit := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,ih]
      cases b : bit a.1 <;> simp [source,inputBits,b,List.filter_cons]
  rw [aux,e,raw,List.filter_append,show (['~','~','~','\n'] : Chars).filter bit = [] from rfl,
    List.nil_append]
  exact List.filter_eq_self.mpr (fun c m => by rcases h c m with rfl|rfl <;> rfl)

private def stream (w : Word) : Tape := w.flatMap (fun a => a.2.2.2.data)

private theorem packet_eq {u : Chars} {w : Word} (h : binary u)
    (e : stream w = encode (doc u)) : w.flatMap packetBits = u := by
  have aux : (u.map Symbol.glyph).filterMap glyph = u := by
    clear e
    induction u with
    | nil => rfl
    | cons c u ih =>
      have t := ih (tail h)
      rcases h c List.mem_cons_self with rfl|rfl <;>
        rw [List.map_cons,List.filterMap_cons,t] <;> rfl
  have proj : w.flatMap packetBits = (stream w).filterMap glyph :=
    List.filterMap_flatMap.symm
  rw [proj,e,encoded,List.filterMap_append,List.filterMap_append,aux,
    show head.filterMap glyph = [] from rfl,show last.filterMap glyph = [] from rfl]
  simp

private theorem direct_iff (w : Word) (u : Chars) :
    direct w = some (doc u) ↔
      (Sync.payload w).any Prod.fst = false ∧ stream w = encode (doc u) := by
  rw [direct,decodePackets]
  have eq : (Sync.payload w).flatMap (fun p => p.2.data) = stream w := List.flatMap_map _ _ _
  rw [eq]
  cases e : (Sync.payload w).any Prod.fst <;> simp [e,decode_iff]

section Tests

open Probe

def rawTest : Probe Char Bool :=
  requirePrefix ['~','~','~','\n'] (done.neg.conj (skipping bit done))

theorem raw_iff (w : Word) : rawTest.run (source w) = true ↔ domain w := by
  have bits (u : Chars) : u.dropWhile bit = [] ↔ binary u := by
    induction u with
    | nil => simp [binary]
    | cons c u ih =>
      by_cases hc : bit c = true
      · have b : c = 'a' ∨ c = 'b' := by simpa [bit] using hc
        simp [List.dropWhile_cons,hc,ih,binary,b]
      · have b : ¬(c = 'a' ∨ c = 'b') := by simpa [bit] using hc
        simp [List.dropWhile_cons,hc,binary,b]
  simp only [rawTest,prefix_iff,conj,neg,map,zip,skipping,done,Bool.and_eq_true,
    Bool.not_eq_true',List.isEmpty_iff,bits]
  simp [domain,raw,and_comm,and_left_comm]

private def readRole (c : Char) : Role := if c = '~' then .fenceOpen else .codeBlock

private def ownerTest : Probe Letter Bool :=
  skipping (fun a => decide (a.2.1 = readRole a.1)) done

private theorem owner_iff {u : Chars} {w : Word} (ne : u ≠ []) (h : binary u)
    (e : source w = raw u) : ownerTest.run w = true ↔ ownership w := by
  have owner (z : Word) :
      ownerTest.run z = true ↔ tags z = (source z).map readRole := by
    induction z with
    | nil => exact iff_of_true rfl rfl
    | cons a z ih =>
      by_cases ha : a.2.1 = readRole a.1
      · simpa [ownerTest,skipping,done,List.dropWhile_cons,ha,tags,source] using ih
      · simp [ownerTest,skipping,done,List.dropWhile_cons,ha,tags,source]
  have t : u.map readRole = List.replicate u.length Role.codeBlock :=
    List.map_eq_replicate_iff.mpr fun c m => by rcases h c m with rfl|rfl <;> rfl
  rw [owner,ownership,e,roles_eq ne h]
  unfold raw
  rw [List.map_append,t]
  rfl

private def fieldTest : Probe Symbol Bool :=
  requirePrefix head (skipping (fun s => (glyph s).isSome) (requirePrefix last done))

private theorem field_iff (xs : Tape) :
    fieldTest.run xs = true ↔ ∃ u, binary u ∧ xs = encode (doc u) := by
  let isBit := fun s => (glyph s).isSome
  have middle (ts : Tape) : ts.dropWhile isBit = last ↔
      ∃ u, binary u ∧ ts = u.map Symbol.glyph ++ last := by
    constructor
    · induction ts with
      | nil => intro h; contradiction
      | cons s ts ih =>
        rw [List.dropWhile_cons]
        split
        · rename_i b
          have ex : ∃ c, s = .glyph c ∧ (c = 'a' ∨ c = 'b') := by
            cases s with
            | glyph c =>
              by_cases hc : bit c = true
              · exact ⟨c,rfl,by simpa [bit] using hc⟩
              · simp [isBit,glyph,hc] at b
            | _ => contradiction
          obtain ⟨c,rfl,hc⟩ := ex
          intro h
          obtain ⟨u,hu,rfl⟩ := ih h
          exact ⟨c::u,by rw [binary,List.forall_mem_cons]; exact ⟨hc,hu⟩,rfl⟩
        · intro h; exact ⟨[],by simp [binary],h⟩
    · rintro ⟨u,h,rfl⟩
      induction u with
      | nil => rfl
      | cons c u ih =>
        have t := ih (tail h)
        rcases h c List.mem_cons_self with rfl|rfl <;> exact t
  dsimp only [isBit] at middle
  rw [fieldTest,prefix_iff]
  simp only [skipping,prefix_iff,done,List.isEmpty_iff,exists_eq_right,List.append_nil,
    middle,encoded]
  constructor
  · rintro ⟨ts,rfl,u,hu,rfl⟩; exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩; exact ⟨_,rfl,u,hu,rfl⟩

private def packetTest : Probe Letter Bool :=
  ⟨fun w => !((Sync.payload w).any Prod.fst) && fieldTest.run (stream w),by
    obtain ⟨Q,m,f,h⟩ := fieldTest.finite
    let bits : PEG.Finite.Domain Bool := ⟨[true,false],by intro b; cases b <;> simp⟩
    let d := PEG.Finite.Domain.prod ⟨m.states,m.all⟩ bits
    let a : Look.DFA (Q × Bool) Letter := ⟨d.values,d.all,fun x q =>
      (x.2.2.2.data.foldr m.step q.1, x.2.2.1 || q.2), (m.eof,false)⟩
    have aux (w : Word) : a.run w = (m.run (stream w),(Sync.payload w).any Prod.fst) := by
      induction w with
      | nil => rfl
      | cons x xs ih =>
        rw [Look.DFA.run_cons,ih]
        simp [a,stream,Sync.payload,Look.DFA.run,List.foldr_append]
    refine ⟨_,a,fun q => !q.2 && f q.1,fun w => ?_⟩
    simp only [aux,h]⟩

/-- Format, roles and packet layout are regular. The candidate payload
is allowed to spell a different binary word at this point. -/
def format : Probe Letter Bool :=
  (Sync.Regular.pull Prod.fst rawTest).conj
    (Layout.probe.conj (ownerTest.conj packetTest))

theorem format_iff (w : Word) :
    format.run w = true ↔ domain w ∧ Layout.probe.run w = true ∧ ownership w ∧
      ∃ u, binary u ∧ direct w = some (doc u) := by
  have rawEq : (Sync.Regular.pull Prod.fst rawTest).run w = true ↔ domain w := raw_iff w
  have p : packetTest.run w = true ↔ ∃ u, binary u ∧ direct w = some (doc u) := by
    simp only [packetTest,Bool.and_eq_true,Bool.not_eq_true',field_iff,direct_iff]
    constructor
    · rintro ⟨no,u,hu,e⟩; exact ⟨u,hu,no,e⟩
    · rintro ⟨u,hu,no,e⟩; exact ⟨no,u,hu,e⟩
  simp only [format,conj,map,zip,Bool.and_eq_true,rawEq,p]
  apply and_congr_right
  rintro ⟨u,ne,h,e⟩
  rw [owner_iff ne h e]

end Tests


/-- Arbitrary binary words are handled here. No bound on the number
of alternations is used in this characterization. -/
theorem equalizer_iff (w : Word) :
    domain w ∧ language w ↔
      format.run w = true ∧ w.flatMap inputBits = w.flatMap packetBits := by
  rw [format_iff,decompose]
  constructor
  · rintro ⟨⟨u,ne,h,e⟩,layout,own,t⟩
    have packed : Packed (source w) := e.symm ▸ fits ne h
    rw [Choices.choice_direct packed,e,parse ne h] at t
    exact ⟨⟨⟨u,ne,h,e⟩,layout,own,u,h,t⟩,(input_eq h e).trans
      (packet_eq h ((direct_iff _ _).mp t).2).symm⟩
  · rintro ⟨⟨⟨u,ne,h,e⟩,layout,own,v,hv,t⟩,eq⟩
    rw [input_eq h e,packet_eq hv ((direct_iff _ _).mp t).2] at eq
    subst v
    refine ⟨⟨u,ne,h,e⟩,layout,own,?_⟩
    have packed : Packed (source w) := e.symm ▸ fits ne h
    rw [Choices.choice_direct packed,e,parse ne h]
    exact t

/-- The full graph on this domain is in the finite-intersection class
exactly when its format-restricted equality of two morphisms is. -/
theorem reduction :
    FiniteMeet (fun w => domain w ∧ language w) ↔
    FiniteMeet (fun w => format.run w = true ∧ w.flatMap inputBits = w.flatMap packetBits) := by
  rw [show (fun w => domain w ∧ language w) = _ from
    funext fun w => propext (equalizer_iff w)]

theorem necessary (h : FiniteMeet language) :
    FiniteMeet (fun w => format.run w = true ∧ w.flatMap inputBits = w.flatMap packetBits) := by
  apply reduction.mp
  have rawOK := Indexed.regularTest Sync.alphabet (Sync.Regular.pull Prod.fst rawTest)
  have e : (fun w => (Sync.Regular.pull Prod.fst rawTest).run w = true) = domain :=
    funext fun w => propext (raw_iff w)
  rw [e] at rawOK
  exact rawOK.finiteMeet.inter h

/-- For every fixed pattern, each run may have arbitrary length.
In particular `['a','b']` includes all nonempty a* b* bodies. -/
theorem bounded_meet (pattern : Chars) :
    FiniteMeet (fun w => domain w ∧ Runs.bounded pattern (w.flatMap inputBits) ∧ language w) := by
  have e : (fun w => domain w ∧ Runs.bounded pattern (w.flatMap inputBits) ∧ language w) =
      (fun w => format.run w = true ∧ Runs.bounded pattern (w.flatMap inputBits) ∧
        w.flatMap inputBits = w.flatMap packetBits) := by
    funext w
    apply propext
    rw [and_left_comm, equalizer_iff,and_left_comm]
  rw [e]
  exact (Indexed.regularTest Sync.alphabet format).finiteMeet.inter
    (Runs.equalizer inputBits packetBits Sync.alphabet pattern)

end CM.Meet.Binary
