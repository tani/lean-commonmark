import CM.Surface.Rounds
import CM.Surface.SmithCore

/-!
# Round starts are rare and unbounded

Each successful loop with n round starts has at least n transfer pairs
immediately after each such start. A factor beginning at that start and
containing a later mark must include the entire intervening transfer.
The proof also handles factors cut strictly inside either transfer.
-/
namespace CM.Surface.Machine
open IG.Smith

def mark : Op → Bool
  | .pop false => true
  | _ => false

def runs (w : List Op) : Prop := Valid w ∧ ∃ n ps, w = loop n ps

private theorem mass_repetitions (u : List Op) (n : Nat) (h : mass mark u = 0) :
    mass mark (List.replicate n u).flatten = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,mass_append,h,ih]

private def gap (k l : Nat) : List Op :=
  (List.replicate k [.dec,.push true]).flatten ++
  [.zero] ++ (List.replicate l [.pop true,.inc]).flatten

private theorem step_split (k l : Nat) : step k l = .pop false :: gap k l := by
  simp [step,gap]

private theorem gap_mass (k l : Nat) : mass mark (gap k l) = 0 := by
  rw [gap,mass_append,mass_append,mass_repetitions _ _ (by rfl),
    mass_repetitions _ _ (by rfl)]
  rfl

private theorem gap_length (k l : Nat) : (gap k l).length = 2*k + 1 + 2*l := by
  have len (n : Nat) (x y : Op) : (List.replicate n [x,y]).flatten.length = 2*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,List.length_cons,
        List.length_cons,List.length_nil]
      omega
  rw [gap,List.length_append,List.length_append,len,len]
  rfl

private theorem rounds_mass (ps : List (Nat × Nat)) :
    mass mark (ps.flatMap (fun p => step p.1 p.2)) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,mass_append,ih,step_split]
    have one : mass mark (.pop false :: gap p.1 p.2) = 1 := by
      change mass mark ([.pop false] ++ gap p.1 p.2) = _
      rw [mass_append,gap_mass]
      rfl
    rw [one,List.length_cons,Nat.add_comm]

theorem loop_mass (n : Nat) (ps : List (Nat × Nat)) : mass mark (loop n ps) = ps.length := by
  rw [loop,mass_append,mass_repetitions _ _ (by rfl),rounds_mass,Nat.zero_add]

private theorem apart_nil (d : Nat) : Apart mark d [] := by
  intro a b c h hmass
  simp only [eq_comm (a := []),List.append_eq_nil_iff] at h
  rw [h.1.2,mass_nil] at hmass
  omega

private theorem apart_plain {x : Op} {d : Nat} {w : List Op} (hx : mark x = false)
    (h : Apart mark d w) : Apart mark d (x :: w) := by
  intro a b c e hb
  cases a with
  | nil =>
    cases b with
    | nil => rw [mass_nil] at hb; omega
    | cons y b =>
      rw [List.nil_append,List.cons_append] at e
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      have m : mass mark (x :: b) = mass mark b := by simp [mass,hx]
      rw [m] at hb
      exact Nat.le_trans (h [] b c eq hb) (Nat.le_succ _)
  | cons y a =>
    rw [List.cons_append,List.cons_append] at e
    exact h a b c (List.cons.inj e).2 hb

private theorem apart_prepend {u w : List Op} {d : Nat} (hu : mass mark u = 0)
    (h : Apart mark d w) : Apart mark d (u ++ w) := by
  induction u with
  | nil => exact h
  | cons x u ih =>
    cases e : mark x with
    | false =>
      apply apart_plain e
      exact ih (by simpa [mass,e] using hu)
    | true => simp [mass,e] at hu

private theorem apart_round {k l d : Nat} {w : List Op} (hk : d ≤ k)
    (h : Apart mark d w) : Apart mark d (step k l ++ w) := by
  rw [step_split,List.cons_append]
  have tail := apart_prepend (gap_mass k l) h
  intro a b c e hb
  cases a with
  | nil =>
    cases b with
    | nil => rw [mass_nil] at hb; omega
    | cons x b =>
      rw [List.nil_append,List.cons_append] at e
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      rw [List.length_cons]
      by_cases z : b.length ≤ (gap k l).length
      · have cut : b = (gap k l).take b.length := by
          rw [← List.take_append_of_le_length (l₂ := w) z,eq,List.take_left]
        have m : mass mark b = 0 := by
          have empty : (gap k l).filter mark = [] :=
            List.length_eq_zero_iff.mp (gap_mass k l)
          rw [cut]
          apply List.length_eq_zero_iff.mpr
          exact List.filter_eq_nil_iff.mpr fun t ht =>
            List.filter_eq_nil_iff.mp empty t (List.mem_of_mem_take ht)
        change 2 ≤ mass mark ([.pop false] ++ b) at hb
        rw [mass_append,m] at hb
        exact False.elim (by change 2 ≤ 1 at hb; omega)
      · rw [gap_length] at z
        omega
  | cons x a =>
    rw [List.cons_append,List.cons_append] at e
    exact tail a b c (List.cons.inj e).2 hb

private theorem rounds_apart (ps : List (Nat × Nat)) (d : Nat)
    (h : ∀ p ∈ ps, d ≤ p.1) :
    Apart mark d (ps.flatMap (fun p => step p.1 p.2)) := by
  induction ps with
  | nil => exact apart_nil d
  | cons p ps ih =>
    rw [List.flatMap_cons]
    exact apart_round (h p (List.mem_cons_self ..))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem rare : CM.IG.Smith.Rare mark runs := by
  intro d
  refine ⟨d,?_⟩
  rintro _ ⟨h,n,ps,rfl⟩ bound
  obtain ⟨len,lower⟩ := loop_shape h
  rw [loop_mass,len] at bound
  exact apart_prepend (mass_repetitions start n rfl)
    (rounds_apart ps d fun p hp => Nat.le_trans bound (lower p hp))

theorem frequent (K : Nat) : ∃ w, runs w ∧ K < CM.IG.Smith.mass mark w := by
  refine ⟨_,⟨loop_witness (K+1),_,_,rfl⟩,?_⟩
  rw [loop_mass,List.length_replicate]
  exact Nat.lt_succ_self K

end CM.Surface.Machine
