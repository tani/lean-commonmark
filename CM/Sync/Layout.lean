import CM.Sync.Document
import CM.Sync.Regular

/-!
# Regular validation of synchronized tree packets

A right-to-left scan tests whether a suffix is packed, contains no symbols,
or is entirely made of replay markers. These three bits suffice to check
the exact placement of the symbol stream, independently of its contents.
-/
namespace CM.Sync.Layout
open TreeCodec

def stream (ps : List Packet) := ps.flatMap fun p => p.2.data

/-- A short packet can only be followed by empty packets. -/
def Packed : List Packet → Prop
  | [] => True
  | (b,c) :: ps => b = false ∧ Packed ps ∧ (c.data.length = 32 ∨ stream ps = [])

theorem packed_split (n : Nat) (ts : List Symbol) :
    Packed ((Pack.split 32 n ts).map (false,·)) := by
  induction n generalizing ts with
  | zero => simp [Pack.split_zero,Packed]
  | succ n ih =>
    rw [Pack.split_succ,List.map_cons,Packed]
    refine ⟨rfl,ih _,?_⟩
    by_cases h : 32 ≤ ts.length
    · left
      simp [Nat.min_eq_left h]
    · right
      rw [stream,List.flatMap_map]
      change (Pack.split 32 n (ts.drop 32)).flatMap Pack.Cell.data = []
      rw [Pack.unpack_prefix,List.drop_eq_nil_of_le (by omega)]
      simp

private theorem cell_eq {c d : Pack.Cell Symbol 32} (h : c.data = d.data) : c = d := by
  cases c
  cases d
  congr

/-- For each length and symbol stream there is at most one packed layout. -/
theorem packed_iff (ps : List Packet) :
    Packed ps ↔ ps = (Pack.split 32 ps.length (stream ps)).map (false,·) := by
  constructor
  · induction ps with
    | nil => intro; rfl
    | cons p ps ih =>
      obtain ⟨b,⟨ds,bound⟩⟩ := p
      rw [Packed]
      rintro ⟨rfl,h,cap⟩
      change ds.length = 32 ∨ stream ps = [] at cap
      have take : (ds ++ stream ps).take 32 = ds := by
        rcases cap with e|e
        · rw [← e,List.take_left]
        · rw [e,List.append_nil,List.take_of_length_le bound]
      have drop : (ds ++ stream ps).drop 32 = stream ps := by
        rcases cap with e|e
        · rw [← e,List.drop_left]
        · rw [e,List.append_nil,List.drop_eq_nil_of_le bound]
      have data : stream ((false,(⟨ds,bound⟩ : Pack.Cell Symbol 32)) :: ps) =
          ds ++ stream ps := by simp [stream]
      rw [List.length_cons,data,Pack.split_succ,List.map_cons,drop]
      rw [List.cons.injEq,Prod.mk.injEq]
      exact ⟨⟨rfl,cell_eq take.symm⟩,ih h⟩
  · intro e
    rw [e]
    exact packed_split _ _

private abbrev State := Bool × Bool × Bool

private def step (p : Packet) (s : State) : State :=
  (!p.1 && s.1 && (p.2.data.length == 32 || s.2.1),
   p.2.data.isEmpty && s.2.1,
   p.1 && p.2.data.isEmpty && s.2.2)

private def machine : IG.Look.DFA State Packet :=
  ⟨[(true,true,true), (true,true,false), (true,false,true), (true,false,false),
    (false,true,true), (false,true,false), (false,false,true), (false,false,false)],
    by rintro ⟨_|_,_|_,_|_⟩ <;> decide,step,(true,true,true)⟩

private theorem run_spec (ps : List Packet) :
    ((machine.run ps).1 = true ↔ Packed ps) ∧
    ((machine.run ps).2.1 = true ↔ stream ps = []) ∧
    ((machine.run ps).2.2 = true ↔ ps = List.replicate ps.length (true,default)) := by
  induction ps with
  | nil => simp [IG.Look.DFA.run,machine,Packed,stream]
  | cons p ps ih =>
    obtain ⟨b,c⟩ := p
    have blank : c = default ↔ c.data = [] := ⟨by rintro rfl; rfl,fun h => cell_eq h⟩
    have data : stream ((b,c)::ps) = c.data ++ stream ps := by simp [stream]
    rw [IG.Look.DFA.run_cons,show machine.step = step from rfl]
    simp [step,ih.1,ih.2.1,ih.2.2,Packed,data,List.replicate_succ,blank,and_assoc]

def packetProbe : IG.Probe Packet Bool := IG.Probe.dfa machine fun s => s.1 || s.2.2

theorem packetProbe_iff (ps : List Packet) :
    packetProbe.run ps = true ↔ Packed ps ∨ ps = List.replicate ps.length (true,default) := by
  change ((machine.run ps).1 || (machine.run ps).2.2) = true ↔ _
  rw [Bool.or_eq_true,(run_spec ps).1,(run_spec ps).2.2]

def probe : IG.Probe Letter Bool := Regular.pull (fun a => a.2.2) packetProbe

theorem probe_iff (w : Word) :
    probe.run w = true ↔ Packed (payload w) ∨
      payload w = List.replicate (payload w).length (true,default) :=
  packetProbe_iff (payload w)

theorem accepts (xs : Chars) : probe.run (annotate xs) = true := by
  rw [probe_iff,payload_eq,packets]
  split
  · exact Or.inl (packed_split _ _)
  · right; simp

end CM.Sync.Layout
