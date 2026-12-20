import CM.Sync.Document
import CM.Sync.Control
import CM.Sync.TreeFence
import CM.Sync.TreeMachine

/-!
# Structural projection of a synchronized annotation

Erase every lexical payload, including label identities. Each remaining
packet contains only opening and closing events. A replay cell is marked
explicitly and carries no event. The positive instances of both separation
arguments always fit. Consequently a replay marker can safely be rejected
by both observers, without consulting the parser.
-/
namespace CM.Sync
open TreeCodec Whole.Lower

abbrev ShapeLetter := Char × Role × Bool × Pack.Cell Surface.Edge 32
abbrev Shape := List ShapeLetter

def project (a : Letter) : ShapeLetter :=
  let p := a.2.2.2
  (a.1,a.2.1,a.2.2.1,
    ⟨p.data.filterMap event,Nat.le_trans (List.length_filterMap_le _ _) p.bound⟩)

def shape (xs : Chars) : Shape := (annotate xs).map project
def shapeLanguage (w : Shape) := ∃ xs, w = shape xs

noncomputable def shapeAlphabet : PEG.Finite.Domain ShapeLetter :=
  let bit : PEG.Finite.Domain Bool := ⟨[false,true],by intro x; cases x <;> decide⟩
  let raw : PEG.Finite.Domain Char := ⟨IG.Classes.chars,IG.Classes.mem_chars⟩
  let tags : PEG.Finite.Domain Role := ⟨allRoles,mem_roles⟩
  let kind : PEG.Finite.Domain Surface.Kind := ⟨Surface.kinds,by intro x; cases x <;> decide⟩
  let edges := bit.prod kind
  let data : PEG.Finite.Domain (Pack.Cell Surface.Edge 32) :=
    ⟨Pack.alphabet edges.values 32,Pack.mem_alphabet _ _ edges.all⟩
  raw.prod (tags.prod (bit.prod data))

def edges (a : ShapeLetter) := a.2.2.2.data
def live (a : ShapeLetter) := !a.2.2.1

@[simp] theorem shape_source (xs : Chars) : (shape xs).map Prod.fst = xs := by
  rw [shape,List.map_map]; exact source_eq xs

theorem shape_tags (xs : Chars) :
    (shape xs).map (fun a => a.2.1) = roles (String.mk xs) (Surface.parse (String.mk xs)) := by
  rw [shape,List.map_map]; exact tags_eq xs

theorem shape_size (xs : Chars) : (shape xs).length = xs.length := by
  rw [shape,List.length_map,length_eq]

def Packed (xs : Chars) := Fits xs (Surface.parse (String.mk xs))

theorem shape_live (xs : Chars) : (shape xs).all live = true ↔ Packed xs := by
  have e : (shape xs).all live = (payload (annotate xs)).all (fun p => !p.1) := by
    rw [shape,payload,List.all_map,List.all_map]; rfl
  rw [e,payload_eq,packets]
  by_cases h : Packed xs
  · have yes := h
    unfold Packed Fits at yes
    rw [if_pos yes]
    simp [h]
  · cases xs with
    | nil => exact False.elim (h (Nat.le_refl 0))
    | cons x xs =>
      have no := h
      unfold Packed Fits at no
      rw [if_neg no]
      simp [List.replicate_succ,h]

theorem shape_edges (xs : Chars) :
    (shape xs).flatMap edges =
      if (shape xs).all live then Surface.outline (Surface.parse (String.mk xs)).trees else [] := by
  have e : (shape xs).flatMap edges =
      ((payload (annotate xs)).flatMap fun p => p.2.data).filterMap event := by
    rw [shape,payload,List.filterMap_flatMap,List.flatMap_map,List.flatMap_map]; rfl
  rw [e,payload_eq,packets]
  split
  · rename_i h
    rw [if_pos ((shape_live xs).mpr h),List.flatMap_map]
    exact (congrArg (List.filterMap event) (Pack.unpack_split _ _ _ h)).trans (events_encode _)
  · rename_i h
    rw [if_neg (mt (shape_live xs).mp h)]
    have nil (n : Nat) :
        (List.replicate n ((true,default) : Packet)).flatMap (fun p => p.2.data) = [] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih]; rfl
    rw [nil]; rfl

theorem balanced (xs : Chars) :
    CIG.Tracks.matchTree [] ((shape xs).flatMap edges) = true := by
  rw [shape_edges]
  split
  · simpa using CIG.Tracks.blocks (Surface.parse (String.mk xs)).trees [] []
  · rfl

/-- All positive witnesses are decoded from packets even for arbitrarily
long programs, deep stacks, or arbitrarily many candidate fence lines. -/
theorem status_packed (xs : Chars) (yes : Stage.status xs = true) : Packed xs := by
  cases hp : Templates.isProgram.run xs with
  | true =>
    obtain ⟨ops,rfl⟩ := (Templates.program_iff _).mp hp
    exact Nat.le_trans (short_machine ops ((Stage.status_program ops).mp yes))
      (Nat.mul_le_mul_right _ (by decide : 6 ≤ 32))
  | false =>
    cases hf : Templates.isFence.run xs with
    | true =>
      obtain ⟨n,ms,rfl,hn⟩ := (Templates.fence_iff _).mp hf
      exact Nat.le_trans (short_fence n ms hn ((Stage.status_fence n ms hn).mp yes))
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ 32))
    | false => simp [Stage.status_outside hp hf] at yes

theorem inspect_program (ops : List Surface.Machine.Op) :
    (Surface.outline (Surface.parse (String.mk (Surface.Machine.program ops))).trees).all
      Surface.permitted = true ↔ Surface.Machine.Valid ops := by
  rw [← Surface.events_annotate,← Surface.observe]
  constructor
  · intro h
    exact (Surface.faithful.machine ops).mp ⟨_,⟨_,rfl⟩,h,Surface.source_annotate _⟩
  · intro h
    obtain ⟨_,⟨xs,rfl⟩,obs,e⟩ := (Surface.faithful.machine ops).mpr h
    have eq := (Surface.source_annotate xs).symm.trans e
    subst xs; exact obs

/-- No glyphs, reference values, or additional query bits are read. -/
def query (w : Shape) : Bool :=
  let xs := w.map Prod.fst
  let es := w.flatMap edges
  w.all live &&
    ((Templates.isProgram.run xs && es.all Surface.permitted) ||
     (Templates.isFence.run xs && decide (es = Surface.surround .codeBlock)))

theorem query_shape (xs : Chars) : query (shape xs) = Stage.status xs := by
  unfold query
  simp only [shape_source,shape_edges]
  cases ok : (shape xs).all live with
  | false =>
    have h := mt (status_packed xs) (mt (shape_live xs).mpr (by simp [ok]))
    simp [Bool.eq_false_iff.mpr h]
  | true =>
    simp only [if_true,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    cases hp : Templates.isProgram.run xs with
    | true =>
      obtain ⟨ops,rfl⟩ := (Templates.program_iff _).mp hp
      have hf : Templates.isFence.run (Surface.Machine.program ops) ≠ true := by
        intro hf
        have e := Fence.template_first ((Templates.fence_iff _).mp hf)
        change some '\\' = some '~' at e
        contradiction
      rw [Bool.eq_false_iff.mpr hf,Bool.false_and,Bool.or_false,Bool.true_and,inspect_program,Stage.status_program]
    | false =>
      cases hf : Templates.isFence.run xs with
      | true =>
        obtain ⟨n,ms,rfl,hn⟩ := (Templates.fence_iff _).mp hf
        simp [Surface.OnlyCode.outline_iff,Surface.FenceIG.only_code_iff _ _ hn,
          Stage.status_fence _ _ hn]
      | false => simp [Stage.status_outside hp hf]

end CM.Sync
