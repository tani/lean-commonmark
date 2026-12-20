import CM.Ext.Language

/-! An intersection uses a single fixed list of ordinary indexed languages
for all inputs, with no shared auxiliary word or existential certificate. -/
namespace CM.IG

variable {T U : Type} {L A B : Lang T}

def FiniteMeet (L : Lang T) : Prop :=
  ∃ ls : List (Lang T), (∀ p ∈ ls, Indexed p) ∧ ∀ w, L w ↔ ∀ p ∈ ls, p w

theorem Indexed.finiteMeet (h : Indexed L) : FiniteMeet L :=
  ⟨[L], by simpa, by simp⟩

theorem FiniteMeet.two (a : Indexed A) (b : Indexed B)
    (eq : ∀ w, L w ↔ A w ∧ B w) : FiniteMeet L := by
  refine ⟨[A,B],?_,?_⟩
  · simp [a,b]
  · simpa using eq

theorem FiniteMeet.inter (a : FiniteMeet A) (b : FiniteMeet B) :
    FiniteMeet (fun w => A w ∧ B w) := by
  obtain ⟨xs,ha,qa⟩ := a
  obtain ⟨ys,hb,qb⟩ := b
  refine ⟨xs ++ ys,?_,?_⟩
  · intro p m
    exact (List.mem_append.mp m).elim (ha p) (hb p)
  · intro w
    simp only [qa,qb]
    simp [or_imp,forall_and]

theorem FiniteMeet.preimage (h : FiniteMeet L) (d : PEG.Finite.Domain U) (f : U → T) :
    FiniteMeet (fun w => L (w.map f)) := by
  obtain ⟨xs,hs,e⟩ := h
  refine ⟨xs.map (fun p w => p (w.map f)),?_,?_⟩
  · intro p m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact (hs q hq).preimage d f
  · intro w; simp [e]

end CM.IG
