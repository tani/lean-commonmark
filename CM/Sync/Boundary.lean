import CM.Sync.Lower
import CM.Sync.Layout
import CM.Sync.Skeleton

/-!
# Which parts of canonicality are still required?

Packet boundaries and per-position alignment are completely determined by
the three tracks. A *decoded* tree and the role assignments suffice if the
layout is checked. Only the regular layout check is used in the converse.
-/
namespace CM.Sync
open IG

def roleTest : Probe Letter Bool :=
  let ok := fun a : Letter => Role.allowed a.1 a.2.1
  ⟨fun w => w.all ok,by
    let m : Look.DFA Bool Letter :=
      ⟨[true,false],by intro b; cases b <;> simp,fun a b => ok a && b,true⟩
    refine ⟨Bool,m,id,fun w => ?_⟩
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [id_eq] at ih ⊢
      rw [Look.DFA.run_cons,List.all_cons,← ih]⟩

theorem roleTest_ok (xs : Chars) : roleTest.run (annotate xs) = true := by
  have zip (w : Word) :
      roleTest.run w = ((source w).zip (tags w)).all (fun a => Role.allowed a.1 a.2) := by
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (Role.allowed a.1 a.2.1 && ·) ih
  rw [zip,source_eq,tags_eq]
  exact roles_allowed _ _

theorem tracks_injective {v w : Word} (a : source v = source w) (b : tags v = tags w)
    (c : payload v = payload w) : v = w := by
  induction v generalizing w with
  | nil => simpa [source] using a.symm
  | cons x v ih =>
    cases w with
    | nil => simp [source] at a
    | cons y w =>
      obtain ⟨ch,r,p⟩ := x
      obtain ⟨ch',r',p'⟩ := y
      simp only [source,tags,payload,List.map_cons,List.cons.injEq] at a b c
      rw [a.1,b.1,c.1,ih a.2 b.2 c.2]

/-- Compatibility with a given unresolved tree, independent of positions.
In the direct case this tests the decoder, without re-encoding the document
or comparing any cell boundaries to the original annotation. -/
def represents (d : Surface.Document) (ps : List Packet) : Prop :=
  if (TreeCodec.encode d).length ≤ 32 * ps.length then decodePackets ps = some d
  else ps.any Prod.fst = true

private theorem packed_no_flag {ps : List Packet} (p : Layout.Packed ps) :
    ps.any Prod.fst = false := by
  rw [(Layout.packed_iff ps).mp p]
  simp

theorem represents_iff (d : Surface.Document) (ps : List Packet)
    (valid : Layout.packetProbe.run ps = true)
    (empty : ps = [] → (TreeCodec.encode d).length = 0) :
    represents d ps ↔ ps = packets ps.length d := by
  unfold represents packets
  dsimp only
  rw [Layout.packetProbe_iff] at valid
  split
  · rename_i fit
    constructor
    · intro h
      have packed : Layout.Packed ps := by
        rcases valid with yes | replay
        · exact yes
        · cases ps with
          | nil => trivial
          | cons x ps =>
            simp only [List.length_cons,List.replicate_succ] at replay
            rw [decodePackets,replay] at h
            simp at h
      have no := packed_no_flag packed
      rw [decodePackets,if_neg (by simp [no] : ¬ ps.any Prod.fst = true),
        TreeCodec.decode_iff] at h
      rw [← h]
      exact (Layout.packed_iff ps).mp packed
    · intro h
      unfold decodePackets
      conv => lhs; rw [h]
      simp only [List.any_map,List.flatMap_map,Function.comp_def]
      have no : ∀ cs : List (Pack.Cell TreeCodec.Symbol 32),
          cs.any (fun _ => false) = false := by simp
      rw [no]
      change TreeCodec.decode ((Pack.split 32 ps.length (TreeCodec.encode d)).flatMap
        Pack.Cell.data) = some d
      rw [Pack.unpack_split _ _ _ fit,TreeCodec.roundtrip]
  · rename_i no
    constructor
    · intro h
      rcases valid with yes | replay
      · rw [packed_no_flag yes] at h; contradiction
      · exact replay
    · intro h
      cases ps with
      | nil => exact False.elim (no (by simp [empty rfl]))
      | cons x ps =>
        simp only [List.length_cons,List.replicate_succ] at h
        rw [h]; rfl

/-- These predicates depend on the actual parser choices. They do not
compare the input word to the canonical encoder. -/
def ownership (w : Word) : Prop :=
  let s := String.mk (source w)
  tags w = roles s (Surface.parse s)

def treeChoice (w : Word) : Prop :=
  represents (Surface.parse (String.mk (source w))) (payload w)

theorem choice_iff (w : Word) (valid : Layout.probe.run w = true) :
    treeChoice w ↔ payload w = packets (source w).length (Surface.parse (String.mk (source w))) := by
  have emp : payload w = [] → (TreeCodec.encode (Surface.parse (String.mk (source w)))).length = 0 := by
    cases w with
    | nil => exact fun _ => rfl
    | cons => simp [payload]
  have h := represents_iff _ _ valid emp
  simpa only [treeChoice,payload,source,List.length_map] using h

theorem decompose (w : Word) :
    language w ↔ Layout.probe.run w = true ∧ ownership w ∧ treeChoice w := by
  constructor
  · rintro ⟨xs,rfl⟩
    have h := Layout.accepts xs
    refine ⟨h,?_,?_⟩
    · simp only [ownership,source_eq,tags_eq]
    · rw [choice_iff _ h,source_eq,payload_eq]
  · rintro ⟨h,owner,tree⟩
    apply (canonical _).mpr
    apply tracks_injective
    · rw [source_eq]
    · rw [tags_eq]; exact owner
    · rw [payload_eq]
      exact (choice_iff _ h).mp tree

end CM.Sync
