import CM.Sync.Reject
import CM.Sync.Union

/-!
# A synchronized Boolean annotation on the entire program family

There are two fixed Aho grammars on pairs of Unicode scalars and bits.
On a positive word one verifies emphasis and the other verifies brackets.
On a negative word each checks a witness of either failure. The resulting
intersection includes negative as well as positive instances, and imposes
one constant result bit on every character of the nonempty paragraph.
-/
namespace CM.Sync.Paragraph
open IG Surface.Machine

def tag (b : Bool) (g : G) :=
  Hom.compile (raw g) (fun c => [(c,b)])

def bad := IG.Union.grammar (tag false Reject.em) (tag false Reject.br)
def factor (g : G) := IG.Union.grammar (tag true g) bad

theorem tag_iff (b : Bool) (g : G) (w : List (Char × Bool)) :
    (tag b g).Generates w ↔ ∃ ops, g.Generates ops ∧ w = (program ops).map (fun c => (c,b)) := by
  have out (xs : Chars) : xs.flatMap (fun c => [(c,b)]) = xs.map (fun c => (c,b)) := by
    induction xs <;> simp_all
  rw [tag, Hom.compile_iff]
  simp only [raw_iff,out]
  constructor
  · rintro ⟨_,⟨u,d,rfl⟩,rfl⟩
    exact ⟨u,d,rfl⟩
  · rintro ⟨u,d,rfl⟩
    exact ⟨_,⟨u,d,rfl⟩,rfl⟩

private theorem bad_iff (w : List (Char × Bool)) :
    bad.Generates w ↔ ∃ ops, ¬ Valid ops ∧ w = (program ops).map (fun c => (c,false)) := by
  simp only [bad, IG.Union.generates_iff,tag_iff,Reject.either_iff,or_and_right,exists_or]

private theorem same_word (u v : List Op) (b : Bool)
    (e : (program u).map (fun c => (c,b)) = (program v).map (fun c => (c,b))) : u = v := by
  apply program_injective
  simpa [List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) e

theorem graph_iff (w : List (Char × Bool)) :
    graph w ↔ (factor emphasis).Generates w ∧ (factor brackets).Generates w := by
  simp only [factor,IG.Union.generates_iff,tag_iff,bad_iff]
  constructor
  · rintro ⟨u,b,h,rfl⟩
    cases b with
    | false =>
      have neg : ¬ Valid u := fun v => Bool.false_ne_true (h.mpr v)
      exact ⟨.inr ⟨u,neg,rfl⟩,.inr ⟨u,neg,rfl⟩⟩
    | true =>
      obtain ⟨a,b⟩ := (op_iff u).mp (h.mp rfl)
      exact ⟨.inl ⟨u,a,rfl⟩,.inl ⟨u,b,rfl⟩⟩
  · have negative : (∃ u, ¬ Valid u ∧ w = (program u).map (fun c => (c,false))) → graph w := by
      rintro ⟨u,neg,e⟩
      exact ⟨u,false,by simp [neg],e⟩
    rintro ⟨a,b⟩
    rcases a with ⟨u,d,e⟩ | neg
    · rcases b with ⟨v,f,t⟩ | neg
      · obtain rfl := same_word u v true (e.symm.trans t)
        have valid := (op_iff _).mpr ⟨d,f⟩
        exact ⟨u,true,by simp [valid],e⟩
      · exact negative neg
    · exact negative neg

theorem graph_meet : FiniteMeet graph :=
  FiniteMeet.two (Indexed.base _) (Indexed.base _) graph_iff

theorem factor_sizes :
    (factor emphasis).rules.length = 61 ∧ (factor brackets).rules.length = 61 :=
  ⟨rfl,rfl⟩

end CM.Sync.Paragraph
