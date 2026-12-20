import CM.Sync.Choices

/-!
# A descending sequence on the original alphabet

Only the first of three ordinary indexed languages varies. All factors
are defined on words of *arbitrary* length. Matching every finite length
cutoff this way does not establish a fixed finite intersection.
-/
namespace CM.Meet
open IG Sync Sync.Choices

/-- For fixed `n` the finite automaton can store a word of length at most
`n` and one overflow state. Its output at each short word is a single bit.
The executable function need not build the automaton or its output table. -/
theorem cutoff_regular {A : Type} (d : PEG.Finite.Domain A) (f : List A → Bool)
    (n : Nat) : IG.Regular (fun w => if w.length ≤ n then f w else true) := by
  let Q := Option (Pack.Cell A n)
  let step : A → Q → Q := fun c q => match q with
    | none => none
    | some t => if h : t.data.length < n then some ⟨c :: t.data,h⟩ else none
  let m : IG.Look.DFA Q A :=
    ⟨none :: (Pack.alphabet d.values n).map some,
      by intro q; cases q <;> simp [Pack.mem_alphabet _ _ d.all],
      step,some ⟨[],Nat.zero_le n⟩⟩
  let out : Q → Bool := fun q => match q with
    | none => true
    | some t => f t.data
  refine ⟨Q,m,out,fun w => ?_⟩
  have inv : m.run w = if h : w.length ≤ n then some ⟨w,h⟩ else none := by
    induction w with
    | nil => simp [IG.Look.DFA.run,m]
    | cons c w ih =>
      rw [IG.Look.DFA.run_cons,ih]
      change step c _ = _
      by_cases h : w.length ≤ n
      · simp only [dif_pos h,List.length_cons,step]
        split <;> split <;> first | rfl | omega
      · rw [dif_neg h,dif_neg (show ¬ (c :: w).length ≤ n by simp; omega)]
  rw [inv]
  split <;> simp_all [out]

/-- Specialize the fixed-length output table to the verified parser check.
This is the only use of the size cutoff in the three factors. -/
def guard (n : Nat) : Probe Letter Bool :=
  ⟨fun w => if w.length ≤ n then (inspect w).ok else true,
    cutoff_regular alphabet (fun w => (inspect w).ok) n⟩

theorem guard_iff (n : Nat) (w : Word) :
    (guard n).run w = true ↔ (w.length ≤ n → language w) := by
  simp only [guard]
  by_cases h : w.length ≤ n <;> simp [h,inspect_iff]

def firstFactor (n : Nat) (w : Word) : Prop :=
  Refined.structureTest w ∧ (guard n).run w = true

def stage (n : Nat) (w : Word) : Prop :=
  firstFactor n w ∧ Refined.left w ∧ Refined.right w

theorem factors (n : Nat) : Indexed (firstFactor n) ∧
    Indexed Refined.left ∧ Indexed Refined.right :=
  ⟨Refined.three.1.filter (guard n),Refined.three.2⟩

theorem stage_iff (n : Nat) (w : Word) :
    stage n w ↔ Refined.accepts w ∧ (w.length ≤ n → language w) := by
  unfold stage firstFactor Refined.accepts
  rw [guard_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem covers {n : Nat} {w : Word} (h : language w) : stage n w :=
  (stage_iff _ _).mpr ⟨Refined.necessary h,fun _ => h⟩

theorem descending {i j : Nat} (h : i ≤ j) {w : Word} (e : stage j w) : stage i w :=
  (stage_iff _ _).mpr ⟨((stage_iff _ _).mp e).1,
    fun l => ((stage_iff _ _).mp e).2 (Nat.le_trans l h)⟩

theorem exact {n : Nat} {w : Word} (h : w.length ≤ n) : stage n w ↔ language w :=
  ⟨fun e => ((stage_iff _ _).mp e).2 h,covers⟩

theorem classification (n : Nat) :
    FiniteMeet (stage n) ∧ ¬ Indexed (stage n) ∧ ¬ Whole.Lower.MCFL (stage n) := by
  obtain ⟨a,b,c⟩ := factors n
  exact ⟨a.finiteMeet.inter (b.finiteMeet.inter c.finiteMeet),
    Sync.lower Prod.fst fullProbe (fun _ h => (Refined.subset ((stage_iff _ _).mp h).1).2)
      (fun xs _ => ⟨_,covers ⟨xs,rfl⟩,source_eq xs⟩)⟩

/-- Countable intersection on precisely the original synchronization alphabet. -/
theorem limit (w : Word) : language w ↔
    Refined.left w ∧ Refined.right w ∧ ∀ n : Nat, firstFactor n w := by
  constructor
  · intro h
    exact ⟨(Refined.necessary h).2.1,(Refined.necessary h).2.2,
      fun n => (covers (n := n) h).1⟩
  · rintro ⟨a,b,c⟩
    exact (exact (Nat.le_refl w.length)).mp ⟨c _,a,b⟩

end CM.Meet
