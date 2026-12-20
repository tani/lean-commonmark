import CM.Nested

namespace CM.Nested
open BlockGrammar

def lineAt (d r : Nat) : Line := ⟨header r,2*d⟩
def markAt (d r : Nat) : Marker := ⟨'+',none,2,lineAt (d+1) r⟩
def child (d r : Nat) : Input := ⟨path (d+1),0,some (lineAt (d+1) r)⟩

theorem openFence (d : Nat) :
    opening ⟨lineAt d 0,none⟩ false = .fence (fHeader 3) := by
  have h : (lineAt d 0).col - (lineAt d 0).col = 0 := Nat.sub_self _
  unfold opening
  rw [show (lineAt d 0).strip 4 = lineAt d 0 from rfl]
  simp only [h]
  rfl

theorem opening_item (d r : Nat) :
    opening ⟨lineAt d (r+1),none⟩ false = .item (markAt d r) := by
  have h : (lineAt d (r+1)).col - (lineAt d (r+1)).col = 0 := Nat.sub_self _
  unfold opening
  rw [show (lineAt d (r+1)).strip 4 = lineAt d (r+1) from rfl]
  simp only [h]
  have marker_ok : marker (lineAt d (r+1)) = some (markAt d r) := by
    have plain : ((lineAt d (r+1)).skip 1).strip 5 = lineAt (d+1) r := by
      rw [show lineAt (d+1) r = ⟨header r, 2*d+1+1⟩ from by simp [lineAt, Nat.mul_succ]]
      cases r <;> rfl
    have one : ((lineAt d (r+1)).skip 1).strip 1 = lineAt (d+1) r := by
      rw [show lineAt (d+1) r = ⟨header r, 2*d+1+1⟩ from by simp [lineAt, Nat.mul_succ]]
      cases r <;> rfl
    have nonblank : (lineAt (d+1) r).blank = false := by cases r <;> rfl
    have w : (lineAt (d+1) r).col - ((lineAt d (r+1)).skip 1).col = 1 := by
      simp only [lineAt,Line.skip]; omega
    have w' : ((lineAt d (r+1)).skip 1).col - (lineAt d (r+1)).col = 1 := by
      simp only [Line.skip]; omega
    let q := (lineAt d (r+1)).skip 1
    let a := q.strip 5
    let gap := if a.blank || a.col - q.col > 4 then 1 else a.col - q.col
    have hmark : derive markerRules ((lineAt d (r+1)).strip 3).chars = some ('+',none,0) := by
      have hy : "-+*".contains '+' = true := by simp (config := { decide := true }) [String.contains, String.any, String.anyAux]
      simp only [derive,markerRules,rule,List.findSome?_cons,show ((lineAt d (r+1)).strip 3).chars = '+' :: ' ' :: header r from rfl,List.head?_cons,Option.bind_eq_bind,Option.bind,hy]
      rfl
    simp only [marker,hmark, Option.bind_eq_bind,Option.bind, Nat.zero_add]
    change some (Marker.mk '+' none (q.col - (lineAt d (r+1)).col + gap) (q.strip gap)) = _
    have gap1 : gap = 1 := by simp [gap,a,q,plain,nonblank,w]
    rw [gap1]
    unfold q
    rw [w',one]
    rfl
  apply Eq.trans (b := (some (Opening.item (markAt d r))).getD .text) _ rfl
  apply congrArg (fun x : Option Opening => x.getD .text)
  apply first_iff.mp
  unfold openingRules
  refine .skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.skip rfl
    (.skip rfl (.skip ?_ (.hit ?_))))))))
  · simp [rule, lineAt,header,marks,guard,show "-_*".contains '+' = false from by simp (config := { decide := true }) [String.contains, String.any, String.anyAux]]
  · simp [rule,marker_ok,guard]

theorem length_lines (n : Nat) (ms : List Nat) (j : Nat) :
    (lines n ms j).size = ms.length+2 := by simp [lines]

theorem path_step (d : Nat) : (path d).push (.item 2) = path (d+1) := by
  apply Array.toList_inj.mp
  simp [path,List.replicate_succ']

theorem first_step (n d r : Nat) (ms : List Nat) (j : Nat) (input : Input)
    (hi : input.idx = 0) (hp : input.path = path d)
    (hv : input.current (lines n ms j) 0 = ⟨lineAt d (r+1),none⟩) :
    instruction (lines n ms j) input (input.beginAt {}) =
    .push (child d r) (fun b => ⟨(Sequence.mk [] none false false false).item
      (markAt d r) b.seq, b.pos,b.refs⟩) := by
  have pos : ¬ (0 ≥ ms.length + 2) := by omega
  simp only [instruction, Input.beginAt, hi, length_lines, pos, ↓reduceIte, hv,
    opening_item]
  change Instruction.push ⟨input.path.push (.item 2),0,some (lineAt (d+1) r)⟩ _ = _
  rw [hp,path_step]
  rfl

end CM.Nested
