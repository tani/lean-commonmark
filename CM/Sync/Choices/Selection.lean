import CM.Sync.Choices.Factor
import CM.Sync.Choices.Exact

/-!
# The effect of references on the two obligations

The order of the proof is important. First compare the complete definition
tape with the source. Then its regular key-set projection suffices for both
choices. Replay words lack this tape and are handled separately.
-/
namespace CM.Sync.Choices
open IG Whole

private theorem stream_le (ps : List Packet) :
    (Layout.stream ps).length ≤ 32 * ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have b := p.2.bound
    change (p.2.data ++ Layout.stream ps).length ≤ _
    rw [List.length_append,List.length_cons,Nat.mul_succ]
    omega

/-- No global hypothesis on the expansion of Markdown is used here. -/
theorem direct_bound {w : Word} {d : Surface.Document} (h : direct w = some d) :
    Fits (source w) d := by
  unfold direct decodePackets at h
  split at h
  · contradiction
  · have e : Layout.stream (payload w) = TreeCodec.encode d :=
      (TreeCodec.decode_iff _ _).mp h
    rw [Fits,← e]
    simpa only [payload,source,List.length_map] using stream_le (payload w)

theorem cases_tree (w : Word) : treeChoice w ↔ directTree w ∨ replayTree w := by
  by_cases h : Packed (source w)
  · simp only [choice_direct h,replayTree,h,not_true,false_and,or_false,directTree]
  · have no : ¬ directTree w := fun ok => h (direct_bound ok)
    have big : ¬ (TreeCodec.encode (Surface.parse (String.mk (source w)))).length ≤
        32 * (payload w).length := by
      simpa only [Packed,Fits,payload,source,List.length_map] using h
    simp only [treeChoice,represents,if_neg big,replayTree,h,not_false_eq_true,
      true_and,no,false_or]

theorem table_of_definitions {w : Word} (h : definitionChoice w) :
    table.run w = Surface.presence (References.extract (normalize (String.mk (source w)))).2 := by
  unfold definitionChoice at h
  cases e : direct w with
  | none => simp [e] at h
  | some d =>
    simp only [e,Option.map,Option.some.injEq] at h
    rw [table_direct e,h]

theorem ownership_of_definitions {w : Word} (h : definitionChoice w) :
    ownership w ↔ roleChoice (table.run w) w := by
  rw [table_of_definitions h]
  rfl

theorem fixed_tree (w : Word) :
    directTree w ↔ definitionChoice w ∧ forestChoice (table.run w) w := by
  constructor
  · intro h
    have d : definitionChoice w := by rw [definitionChoice,h]; rfl
    refine ⟨d,?_⟩
    rw [forestChoice,h,table_of_definitions d]; rfl
  · rintro ⟨d,f⟩
    rw [forestChoice,table_of_definitions d] at f
    unfold definitionChoice at d
    unfold directTree
    cases e : direct w with
    | none => simp [e] at d
    | some u =>
      simp only [e,Option.map,Option.some.injEq] at d f
      obtain ⟨ds,ts⟩ := u
      change ds = _ at d
      change ts = _ at f
      rw [d,f]; rfl

/-- This is the exact parser graph on every direct word. The definition
tape is checked once, and both other constraints use the same finite
observation of the candidate. -/
theorem fixed_direct (w : Word) :
    directLanguage w ↔ Layout.probe.run w = true ∧ definitionChoice w ∧
      forestChoice (table.run w) w ∧ roleChoice (table.run w) w := by
  constructor
  · intro ok
    have t := (fixed_tree _).mp (direct_recovery _ ok)
    obtain ⟨l,r,_⟩ := (decompose w).mp ok.1
    exact ⟨l,t.1,t.2,(ownership_of_definitions t.1).mp r⟩
  · rintro ⟨l,d,f,r⟩
    have h := (fixed_tree w).mpr ⟨d,f⟩
    refine ⟨(decompose _).mpr ⟨l,(ownership_of_definitions d).mpr r,
      (cases_tree _).mpr (Or.inl h)⟩,?_⟩
    rw [h]; rfl

def fallback (w : Word) : Prop := Layout.probe.run w = true ∧ replayTree w ∧ ownership w

theorem partition (w : Word) : language w ↔ directLanguage w ∨ fallback w := by
  constructor
  · intro h
    obtain ⟨l,r,t⟩ := (decompose _).mp h
    rcases (cases_tree _).mp t with live | flag
    · exact .inl ⟨h,by rw [live]; rfl⟩
    · exact .inr ⟨l,flag,r⟩
  · rintro (⟨h,_⟩|⟨l,t,r⟩)
    · exact h
    · exact (decompose _).mpr ⟨l,r,(cases_tree _).mpr (.inr t)⟩

def replayFlag : Probe Letter Bool :=
  let bit : Look.DFA Bool Letter :=
    ⟨[false,true],by intro b;cases b <;> decide,fun a b => a.2.2.1 || b,false⟩
  ⟨fun w => (payload w).any Prod.fst,by
    refine ⟨Bool,bit,id,fun w => ?_⟩
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (a.2.2.1 || ·) ih⟩

theorem flag_iff (w : Word) :
    fallback w ↔ language w ∧ replayFlag.run w = true := by
  constructor
  · intro h
    exact ⟨(partition _).mpr (.inr h),h.2.1.2⟩
  · rintro ⟨h,b⟩
    rcases (partition _).mp h with d | f
    · have yes := d.2
      change (payload w).any Prod.fst = true at b
      simp [direct,decodePackets,b] at yes
    · exact f

theorem direct_iff_flag (w : Word) :
    directLanguage w ↔ language w ∧ replayFlag.neg.run w = true := by
  change directLanguage w ↔ language w ∧ (!replayFlag.run w) = true
  constructor
  · rintro ⟨l,d⟩
    refine ⟨l,?_⟩
    cases e : replayFlag.run w with
    | false => rfl
    | true =>
      change (payload w).any Prod.fst = true at e
      simp [direct,decodePackets,e] at d
  · rintro ⟨l,no⟩
    rcases (partition _).mp l with d|f
    · exact d
    · rw [((flag_iff _).mp f).2] at no; contradiction

theorem partition_iff :
    FiniteMeet language ↔ FiniteMeet directLanguage ∧ FiniteMeet fallback := by
  constructor
  · intro h
    constructor
    · rw [show directLanguage = _ from funext fun w => propext (direct_iff_flag w)]
      exact h.inter (Indexed.regularTest alphabet replayFlag.neg).finiteMeet
    · rw [show fallback = _ from funext fun w => propext (flag_iff w)]
      exact h.inter (Indexed.regularTest alphabet replayFlag).finiteMeet
  · rintro ⟨a,b⟩
    rw [show language = _ from funext fun w => propext (partition w)]
    exact a.union b

theorem fallback_off_runs {w : Word} (h : fallback w) : ¬twoRuns w :=
  fun r => h.2.1.1 (pair_packed r)

/-- A sufficient criterion. These hypotheses have not been discharged
on unrestricted Markdown. The presence selector needs no such hypothesis. -/
theorem by_tables (defs : FiniteMeet definitionChoice)
    (trees : ∀ m, FiniteMeet (forestChoice m))
    (roles : ∀ m, FiniteMeet (roleChoice m)) : FiniteMeet directLanguage := by
  rw [show directLanguage = _ from funext fun w => propext (fixed_direct w)]
  exact (Indexed.regularTest alphabet Layout.probe).finiteMeet.inter
    (defs.inter ((FiniteMeet.select alphabet table forestChoice trees).inter
      (FiniteMeet.select alphabet table roleChoice roles)))

end CM.Sync.Choices
