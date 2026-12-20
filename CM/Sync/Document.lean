import CM.Sync.Pack
import CM.Sync.Tree
import CM.Sync.Role
import CM.Surface

/-!
# Synchronized syntax

A scalar has one local role and a bounded piece of the preorder stream.
The pieces form a separate sequential track. Their boundaries are not
claimed to be subtree boundaries. The exceptional replay mode is explicit
and never truncates a tree. The syntax-only projection erases lexical values.
-/
namespace CM.Sync
open TreeCodec
abbrev Packet := Bool × Pack.Cell Symbol 32
abbrev Letter := Char × Role × Packet
abbrev Word := List Letter

noncomputable def alphabet : PEG.Finite.Domain Letter :=
  let bits : PEG.Finite.Domain Bool := ⟨[false,true],by intro x; cases x <;> decide⟩
  let raw : PEG.Finite.Domain Char := ⟨IG.Classes.chars,IG.Classes.mem_chars⟩
  let tags : PEG.Finite.Domain Role := ⟨allRoles,mem_roles⟩
  let data : PEG.Finite.Domain (Pack.Cell Symbol 32) :=
    ⟨Pack.alphabet TreeCodec.alphabet 32,Pack.mem_alphabet _ _ mem_alphabet⟩
  raw.prod (tags.prod (bits.prod data))

def Fits (xs : Chars) (d : Surface.Document) := (encode d).length ≤ 32 * xs.length

def packets (n : Nat) (d : Surface.Document) : List Packet :=
  let ts := encode d
  if ts.length ≤ 32 * n then
    (Pack.split 32 n ts).map (false,·)
  else List.replicate n (true,default)

theorem packets_length (n : Nat) (d : Surface.Document) : (packets n d).length = n := by
  unfold packets
  dsimp only
  split
  · simp [Pack.split_length]
  · simp

def align (xs : Chars) (d : Surface.Document) : Word :=
  xs.zip ((roles (String.mk xs) d).zip (packets xs.length d))

def annotate (xs : Chars) : Word := align xs (Surface.parse (String.mk xs))

def language (w : Word) : Prop := ∃ xs, w = annotate xs

def source (w : Word) := w.map Prod.fst
def tags (w : Word) := w.map fun a => a.2.1
def payload (w : Word) := w.map fun a => a.2.2

private theorem zip_eq {A B : Type} (xs : List A) (ys : List B) (e : ys.length = xs.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      have h := ih ys (by simpa using e)
      simp [h.1,h.2]

theorem aligned (xs : Chars) (d : Surface.Document) :
    source (align xs d) = xs ∧ tags (align xs d) = roles (String.mk xs) d ∧
      payload (align xs d) = packets xs.length d := by
  let rs := roles (String.mk xs) d
  let ps := packets xs.length d
  have er : rs.length = xs.length := roles_length _ _
  have ep : ps.length = xs.length := packets_length _ _
  have a := zip_eq xs (rs.zip ps) (by simp [er,ep])
  have b := zip_eq rs ps (ep.trans er.symm)
  refine ⟨a.1,?_,?_⟩
  · exact (List.map_map.symm.trans (congrArg (List.map Prod.fst) a.2)).trans b.1
  · exact (List.map_map.symm.trans (congrArg (List.map Prod.snd) a.2)).trans b.2

@[simp] theorem source_eq (xs : Chars) : source (annotate xs) = xs := (aligned xs _).1

theorem length_eq (xs : Chars) : (annotate xs).length = xs.length := by
  simpa only [source,List.length_map] using congrArg List.length (source_eq xs)

theorem tags_eq (xs : Chars) :
    tags (annotate xs) = roles (String.mk xs) (Surface.parse (String.mk xs)) :=
  (aligned xs _).2.1

theorem payload_eq (xs : Chars) :
    payload (annotate xs) = packets xs.length (Surface.parse (String.mk xs)) :=
  (aligned xs _).2.2

theorem canonical (w : Word) : language w ↔ w = annotate (source w) := by
  constructor
  · rintro ⟨xs,rfl⟩; rw [source_eq]
  · exact fun h => ⟨_,h⟩

/-- Decode from syntax bits only, without inspecting a single source character.
This is deliberately partial on malformed words and replay records. -/
def decodePackets (ps : List Packet) : Option Surface.Document :=
  if ps.any (fun p => p.1) then none
  else decode (ps.flatMap fun p => p.2.data)

def direct (w : Word) := decodePackets (payload w)

def readTree (w : Word) : Option Surface.Document :=
  if (payload w).any (fun p => p.1) then some (Surface.parse (String.mk (source w)))
  else direct w

theorem direct_fits (xs : Chars) (d : Surface.Document) (h : Fits xs d) :
    direct (align xs d) = some d := by
  rw [direct,(aligned xs d).2.2,decodePackets,packets]
  simp only [if_pos (show (encode d).length ≤ 32 * xs.length from h),List.any_map,
    List.flatMap_map,Function.comp_def]
  have no (cs : List (Pack.Cell Symbol 32)) : cs.any (fun _ => false) = false := by simp
  rw [no]
  change decode ((Pack.split 32 xs.length (encode d)).flatMap Pack.Cell.data) = some d
  rw [Pack.unpack_split _ _ _ h,TreeCodec.roundtrip]

theorem direct_iff (xs : Chars) :
    direct (annotate xs) = some (Surface.parse (String.mk xs)) ↔
      Fits xs (Surface.parse (String.mk xs)) := by
  refine ⟨?_,direct_fits _ _⟩
  intro h
  by_cases fit : Fits xs (Surface.parse (String.mk xs))
  · exact fit
  cases xs with
  | nil => exact False.elim (fit (by exact Nat.le_refl 0))
  | cons x xs =>
    simp only [Fits,List.length_cons] at fit
    rw [direct,payload_eq,decodePackets,packets] at h
    simp [fit,List.replicate_succ] at h

theorem read_annotate (xs : Chars) :
    readTree (annotate xs) = some (Surface.parse (String.mk xs)) := by
  rw [readTree,source_eq]
  split
  · rfl
  · rename_i no
    apply (direct_iff xs).mpr
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x xs =>
      apply Classical.byContradiction
      intro fit
      simp only [Fits,List.length_cons] at fit
      rw [payload_eq,packets] at no
      simp [fit,List.replicate_succ] at no

def reconstruct (w : Word) := (readTree w).map Surface.interpret

theorem reconstruct_eq (s : String) :
    reconstruct (annotate s.toList) = some (CM.parse s) := by
  rw [reconstruct,read_annotate]; exact congrArg some (Surface.interpret_parse s)

theorem parses_iff (s : String) (d : CM.Document) :
    CM.Parses s d ↔ reconstruct (annotate s.toList) = some d := by
  rw [reconstruct_eq,CM.parses_iff,Option.some.injEq,eq_comm]

theorem html_eq (s : String) :
    (reconstruct (annotate s.toList)).map Html.render = some (CM.toHtml s) := by
  rw [reconstruct_eq]; rfl

/-- Verification replays the encoder. Decoding an already verified packed
stream requires only its packets. These operations have different costs. -/
def check (w : Word) : Option Surface.Document :=
  if w = annotate (source w) then readTree w else none

theorem check_iff (w : Word) (d : Surface.Document) :
    check w = some d ↔ language w ∧ d = Surface.parse (String.mk (source w)) := by
  rw [check,canonical]
  split
  · rename_i e
    conv => lhs; lhs; arg 1; rw [e]
    rw [read_annotate,Option.some.injEq,and_iff_right e,eq_comm]
  · simp_all

end CM.Sync
