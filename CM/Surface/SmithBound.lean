import CM.Surface.SmithPump
import CM.Surface.SmithPath
import CM.Ext.Language

/-!
# The finite bound on the number of marks in a rare indexed language

A cover lists the possible endpoint/profile labels of all inner loops.
Passing through a positive context deletes the outer label from that
cover. At an additive split with both summands positive, both subloops
therefore have at most half the outer weight budget. Unary chains with
zero contribution require no bound on the length of the derivation.
-/
namespace CM.IG.Smith

variable {N F T : Type} (g : Grammar N F T) (m : T → Bool)

def Cover (s : List F) (x y : Option N) (labels : List (Label N)) : Prop :=
  ∀ {t u v i j}, Wrap g m s x y t u v i → Loop g m t u v j → label g m t u v ∈ labels

def NoReturn : Prop :=
  ∀ {s t x y u v i j}, Wrap g m s x y t u v i →
    Reach g x s → Productive g y s → Loop g m t u v j →
    label g m s x y = label g m t u v → i = 0

variable {s t : List F} {x y u v : Option N} {i j k : Nat}

/-- Descending past any positive contribution at least halves the
bound, regardless of the magnitude of that contribution. -/
private theorem descend (safe : NoReturn g m) (outer : Loop g m s x y k)
    (r : Reach g x s) (p : Productive g y s)
    {labels : List (Label N)} (h : Cover g m s x y labels)
    (wrap : Wrap g m s x y t u v i)
    (ih : Reach g u t → Productive g v t →
      ∀ slots, Cover g m t u v slots → j ≤ 2 ^ slots.length) :
    j ≤ 2 ^ labels.length ∧ (0 < i → 2 * j ≤ 2 ^ labels.length) := by
  classical
  obtain ⟨ru,pv⟩ := wrap_valid g m wrap r p
  constructor
  · exact ih ru pv labels (fun e => h (wrap_trans g m wrap e))
  · intro hi
    have here := h (wrap_nil g m) outer
    have smaller : Cover g m t u v (labels.erase (label g m s x y)) := by
      intro z a b w n e path
      have whole := wrap_trans g m wrap e
      have different : label g m z a b ≠ label g m s x y := by
        intro eq
        have := safe whole r p path eq.symm
        omega
      exact (List.mem_erase_of_ne different).mpr (h whole path)
    have le := ih ru pv _ smaller
    rw [List.length_erase_of_mem here] at le
    have e : 2 ^ (labels.length - 1) * 2 = (2 : Nat) ^ labels.length := by
      rw [← Nat.pow_succ]
      exact congrArg (fun n => 2 ^ n) (Nat.sub_add_cancel (List.length_pos_of_mem here))
    omega

theorem loop_bound (safe : NoReturn g m) (path : Loop g m s x y k)
    (r : Reach g x s) (p : Productive g y s) :
    ∀ labels, Cover g m s x y labels → k ≤ 2 ^ labels.length := by
  induction path with
  | nil => intro _ _; exact Nat.zero_le _
  | flat _ bound =>
    intro labels _
    exact Nat.le_trans bound (Nat.pow_pos (by decide : 0 < 2))
  | @trans s x y z i j left right il ir =>
    intro labels h
    have path := Loop.trans left right
    obtain ⟨li,l⟩ := descend g m safe path r p h (wrap_left g m right) il
    obtain ⟨rj,q⟩ := descend g m safe path r p h (wrap_right g m left) ir
    by_cases hi : 0 < i
    · by_cases hj : 0 < j
      · specialize l hj
        specialize q hi
        omega
      · omega
    · omega
  | @lift s x y f u v i b push inner pop bound ih =>
    intro labels h
    have path := Loop.lift push inner pop bound
    obtain ⟨le,lt⟩ := descend g m safe path r p h (wrap_lift g m push pop) ih
    have pos := Nat.pow_pos (n := labels.length) (by decide : 0 < 2)
    by_cases hb : 0 < b
    · specialize lt hb
      omega
    · omega

private theorem universal :
    ∃ labels : List (Label N), ∀ s x y, Reach g x s → Productive g y s →
      Cover g m s x y labels := by
  obtain ⟨labels,all⟩ := finite_labels g m
  refine ⟨labels,?_⟩
  intro s x y r p t u v i j h path
  have pv := (wrap_valid g m h r p).2
  exact all _ _ _ (loop_prod g m path pv) pv

/-- Smith's rarity conclusion, with an explicit bound in terms of
the arity and a finite cover of the productive labels. -/
theorem bounded (rare : Rare m g.Generates) :
    ∃ K, ∀ w, g.Generates w → mass m w ≤ K := by
  obtain ⟨labels,all⟩ := universal g m
  have safe : NoReturn g m := by
    intro s t x y u v i j
    exact pump g m rare
  have root : Reach g (some g.start) [] := by
    refine ⟨[],[],?_⟩
    intro w hw
    simpa using hw
  have leaf : Productive g none [] := ⟨[],rfl⟩
  refine ⟨arity g ^ (2 ^ labels.length),?_⟩
  intro w hw
  by_cases pos : 0 < mass m w
  · obtain ⟨k,path,le⟩ := marked_branch g m hw pos
    have cap := loop_bound g m safe path root leaf labels (all _ _ _ root leaf)
    exact Nat.le_trans le (Nat.pow_le_pow_right (arity_pos g) cap)
  · omega

theorem indexed_bounded {L : Lang T} (m : T → Bool) (h : Indexed L) (rare : Rare m L) :
    ∃ K, ∀ w, L w → mass m w ≤ K := by
  obtain ⟨N,F,g,hg⟩ := h
  have e : L = g.Generates := funext fun w => propext (hg w).symm
  rw [e] at rare ⊢
  exact bounded g m rare

end CM.IG.Smith
