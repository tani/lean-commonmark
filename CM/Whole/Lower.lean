import CM.Conventional

/-!
# Transferring the fence obstruction to full document encodings

An observer of a serialized syntax tree has finite control. A separate
letter projection erases syntax and recovers the source. Compose both
with the existing two-counter proof, retaining the bound on every
accepting state. This avoids any assumption about closure of MCFLs.

The syntax observer need only work on words in the proposed language.
In particular it need not check matching brackets or the serialization.
-/
namespace CM.Whole.Lower

variable {T Q X : Type}

def MCFL (L : List T → Prop) : Prop :=
  ∃ g : MCFG T, ∀ w, g.Generates w ↔ L w

def Conventional (L : List T → Prop) : Prop :=
  ∃ g : Linearization.Grammar T, ∀ w, g.Generates w ↔ L w

theorem Conventional.mcfl {L : List T → Prop} (h : Conventional L) : MCFL L := by
  obtain ⟨g,e⟩ := h
  exact ⟨g.translate, fun w => (g.translated_iff w).trans (e w)⟩

structure Observer (T Q : Type) where
  states : List Q
  all : ∀ q, q ∈ states
  start : Q
  step : Q → T → Q
  accept : Q → Prop

namespace Observer

variable (o : Observer T Q) (read : T → Option Char)

def run (w : List T) := w.foldl o.step o.start

def slice (L : List T → Prop) (xs : Chars) : Prop :=
  ∃ w, L w ∧ o.accept (o.run w) ∧ w.filterMap read = xs

def product (c : Counter Char X) : Counter T (X × Q) where
  states := c.states.flatMap fun p => o.states.map (p,·)
  all := by
    rintro ⟨p,q⟩
    exact List.mem_flatMap.mpr ⟨p,c.all _,List.mem_map.mpr ⟨q,o.all _,rfl⟩⟩
  step pq t :=
    let out := match read t with
      | none => (pq.1,0,0)
      | some x => c.step pq.1 x
    ((out.1,o.step pq.2 t),out.2)
  cap := c.cap
  bound := by
    intro pq t
    cases read t with
    | none => exact Nat.zero_le _
    | some x => exact c.bound pq.1 x

theorem product_run (c : Counter Char X) (p : X) (q : Q) (w : List T) :
    (o.product read c).run (p,q) w =
      let out := c.run p (w.filterMap read)
      ((out.1,w.foldl o.step q),out.2) := by
  induction w generalizing p q with
  | nil => rfl
  | cons t w ih =>
    cases e : read t with
    | none =>
      rw [Counter.run]
      simp only [product,e,List.filterMap_cons,List.foldl_cons,Nat.zero_add] at ih ⊢
      exact ih _ _
    | some x =>
      rw [Counter.run]
      simp only [product,e,List.filterMap_cons,List.foldl_cons,Counter.run] at ih ⊢
      rw [ih]

/-- Sum of finitely many per-state slopes bounds all accepting states. -/
private theorem uniform {R : Q → Nat → Prop}
    (mono : ∀ q i j, i ≤ j → R q i → R q j)
    (existsR : ∀ q, ∃ i, R q i) (qs : List Q) :
    ∃ i, ∀ q ∈ qs, R q i := by
  induction qs with
  | nil => exact ⟨0,by simp⟩
  | cons q qs ih =>
    obtain ⟨i,hi⟩ := existsR q
    obtain ⟨j,hj⟩ := ih
    refine ⟨i+j,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | h
    · exact mono _ _ _ (Nat.le_add_right ..) hi
    · exact mono _ _ _ (Nat.le_add_left ..) (hj k h)

/-- A regular restriction followed by letter erasure still satisfies the
finite-fiber linear bound, if the original language is multiple context-free. -/
theorem bounded {L : List T → Prop} (hL : MCFL L)
    (c : Counter Char X) (p r : X)
    (finite : ∀ a, ∃ N, ∀ b xs, o.slice read L xs →
      c.run p xs = (r,a,b) → b ≤ N) :
    ∃ K, ∀ a b xs, o.slice read L xs →
      c.run p xs = (r,a,b) → b ≤ K*(a+1) := by
  obtain ⟨g,hg⟩ := hL
  let R (q : Q) (K : Nat) := o.accept q →
    ∀ a b w, g.Generates w → (o.product read c).run (p,o.start) w = ((r,q),a,b) →
      b ≤ K*(a+1)
  have mono : ∀ q i j, i ≤ j → R q i → R q j :=
    fun _ _ _ le f h a b w hw count =>
      Nat.le_trans (f h a b w hw count) (Nat.mul_le_mul_right _ le)
  have per : ∀ q, ∃ K, R q K := by
    intro q
    by_cases hq : o.accept q
    · have f : ∀ a, ∃ N, ∀ b w, g.Generates w →
          (o.product read c).run (p,o.start) w = ((r,q),a,b) → b ≤ N := by
        intro a
        obtain ⟨N,hN⟩ := finite a
        refine ⟨N,fun b w hw count => ?_⟩
        have e : c.run p (w.filterMap read) = (r,a,b) ∧ o.run w = q := by
          rw [product_run] at count
          cases hc : c.run p (w.filterMap read) with
          | mk x counts =>
            rw [hc] at count
            simp only [Prod.mk.injEq] at count
            exact ⟨by rw [count.1.1,count.2],count.1.2⟩
        exact hN b _ ⟨w,(hg w).mp hw,e.2.symm ▸ hq,rfl⟩ e.1
      obtain ⟨K,hK⟩ := g.bounded (o.product read c) (p,o.start) (r,q) f
      exact ⟨K,fun _ => hK⟩
    · exact ⟨0, fun h => False.elim (hq h)⟩
  obtain ⟨K,hK⟩ := uniform mono per o.states
  refine ⟨K,?_⟩
  rintro a b _ ⟨w,hw,hq,rfl⟩ count
  apply hK (o.run w) (o.all _) hq a b w ((hg w).mpr hw)
  rw [product_run,count]
  rfl

/-- It suffices to know how the observation behaves on the regular
fence family. Its behavior on all other documents can be arbitrary. -/
theorem not_mcfl (L : List T → Prop)
    (law : ∀ n ms, 3 ≤ n →
      (o.slice read L (Multi.source n ms) ↔ ∀ m ∈ ms, m < n)) : ¬ MCFL L :=
  fun h => Multi.FSM.no_linear _ law
    (o.bounded read h Multi.FSM.counter .start .done (Multi.FSM.bounded _ law))

end Observer

def Graph (encode : Chars → Document → List T) (w : List T) : Prop :=
  ∃ xs, w = encode xs (CM.parse (String.mk xs))

variable (encode : Chars → Document → List T) (o : Observer T Q) (read : T → Option Char)

theorem graph_not_mcfl
    (source : ∀ xs d, (encode xs d).filterMap read = xs)
    (query : ∀ xs d, o.accept (o.run (encode xs d)) ↔ Multi.seesX d) :
    ¬ MCFL (Graph encode) := by
  apply o.not_mcfl read
  intro n ms hn
  rw [← Multi.observed_iff n ms hn,Multi.observed_parse]
  constructor
  · rintro ⟨_,⟨xs,rfl⟩,ok,e⟩
    rw [source] at e
    rw [← e]
    exact (query _ _).mp ok
  · intro ok
    exact ⟨_,⟨_,rfl⟩,(query _ _).mpr ok,source _ _⟩

theorem graph_not_conventional
    (source : ∀ xs d, (encode xs d).filterMap read = xs)
    (query : ∀ xs d, o.accept (o.run (encode xs d)) ↔ Multi.seesX d) :
    ¬ Conventional (Graph encode) :=
  fun h => graph_not_mcfl encode o read source query h.mcfl

end CM.Whole.Lower
