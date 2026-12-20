import CM.Surface.SmithCore

/-! A stack is observed through productivity and marked productivity.
There are finitely many observations, including when the type of possible
nonterminal names is infinite. A common stack prefix respects this
equivalence: cut a derivation where it first consumes that prefix. -/
namespace CM.IG.Smith
variable {N F T : Type} (g : Grammar N F T) (m : T → Bool)

def heads : List N := g.rules.map fun r => match r with
  | .copy x _ | .pop x .. | .push x .. => x

theorem head_mem {x s w} (h : g.Derives x s w) : x ∈ heads g := by
  cases h with
  | copy h _ | push h _ | pop h _ => exact List.mem_map.mpr ⟨_,h,rfl⟩

private noncomputable def options (ns : List N) : List (N → Bool → Prop) := by
  classical
  exact match ns with
  | [] => [fun _ _ => False]
  | x :: rest => (options rest).flatMap fun f =>
    [False,True].flatMap fun a => [False,True].map fun b =>
      fun y t => if y = x then (if t then a else b) else f y t

private theorem options_cover (ns : List N) (p : N → Bool → Prop) :
    ∃ f ∈ options ns, (∀ x ∈ ns, f x = p x) ∧ (∀ x, x ∉ ns → ∀ b, ¬ f x b) := by
  classical
  have bit (a : Prop) : a ∈ [False,True] := by
    by_cases h : a <;> simp [h]
  induction ns with
  | nil => exact ⟨_,List.mem_cons_self,by simp,by simp⟩
  | cons n ns ih =>
    obtain ⟨f,hf,hp,hz⟩ := ih
    rw [options]
    refine ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_flatMap.mpr
      ⟨_,bit (p n true),List.mem_map.mpr ⟨_,bit (p n false),rfl⟩⟩⟩,?_,?_⟩
    · intro x h
      funext b
      rcases List.mem_cons.mp h with rfl | h
      · cases b <;> simp
      · by_cases e : x = n
        · subst x; cases b <;> simp
        · simp [e,hp _ h]
    · intro x h b
      simp only [List.mem_cons,not_or] at h
      simpa only [if_neg h.1] using hz x h.2 b

noncomputable def profiles := options (heads g)

theorem profile_mem (s : List F) : profile g m s ∈ profiles g := by
  obtain ⟨f,hf,agree,off⟩ := options_cover (heads g) (profile g m s)
  suffices f = profile g m s by rw [← this]; exact hf
  funext x b
  by_cases hx : x ∈ heads g
  · rw [agree x hx]
  · apply propext
    exact iff_of_false (off x hx b) (fun ⟨_,h,_⟩ => hx (head_mem g h))

theorem transfer {s t : List F} (h : profile g m s = profile g m t)
    {x r w} (d : g.Derives x r w) :
    ∀ p, r = p ++ s → ∃ u, g.Derives x (p ++ t) u ∧ (0 < mass m w → 0 < mass m u) := by
  refine Grammar.Derives.rec
    (motive_1 := fun x r w _ => ∀ p, r = p ++ s →
      ∃ u, g.Derives x (p ++ t) u ∧ (0 < mass m w → 0 < mass m u))
    (motive_2 := fun r rhs w _ => ∀ p, r = p ++ s →
      ∃ u, g.Expands (p ++ t) rhs u ∧ (0 < mass m w → 0 < mass m u))
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs r w mem _ ih p e
    obtain ⟨u,hu,ok⟩ := ih p e
    exact ⟨_,.copy mem hu,ok⟩
  · intro x y f r w mem _ ih p e
    obtain ⟨u,hu,ok⟩ := ih (f::p) (by rw [e]; rfl)
    exact ⟨_,.push mem hu,ok⟩
  · intro x f rhs r w mem he ih p e
    cases p with
    | nil =>
      have orig : profile g m s x (decide (0 < mass m w)) :=
        ⟨w, by rw [List.nil_append] at e; rw [← e]; exact .pop mem he,of_decide_eq_true⟩
      rw [h] at orig
      obtain ⟨u,hu,ok⟩ := orig
      exact ⟨_,hu,fun pos => ok (decide_eq_true pos)⟩
    | cons a p =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨u,hu,ok⟩ := ih p eq
      exact ⟨_,.pop mem hu,ok⟩
  · intro r p _
    exact ⟨_,.nil,id⟩
  · intro c rhs r w _ ih p e
    obtain ⟨u,hu,ok⟩ := ih p e
    refine ⟨_,.terminal hu,?_⟩
    simp only [mass,List.filter_cons] at *
    split <;> first | exact ok | simp
  · intro x rhs r w v _ _ ih iz p e
    obtain ⟨u,hu,ok⟩ := ih p e
    obtain ⟨z,hz,oz⟩ := iz p e
    refine ⟨_,.child hu hz,?_⟩
    rw [mass_append,mass_append]
    omega

theorem profile_cons {s t : List F} (h : profile g m s = profile g m t) (f : F) :
    profile g m (f::s) = profile g m (f::t) := by
  funext x b
  apply propext
  constructor
  · rintro ⟨w,d,k⟩
    obtain ⟨u,hu,ok⟩ := transfer g m h d [f] rfl
    exact ⟨_,hu,ok ∘ k⟩
  · rintro ⟨w,d,k⟩
    obtain ⟨u,hu,ok⟩ := transfer g m h.symm d [f] rfl
    exact ⟨_,hu,ok ∘ k⟩

theorem finite_labels :
    ∃ labels : List (Label N), ∀ s x y, Productive g x s → Productive g y s →
      label g m s x y ∈ labels := by
  let states := none :: (heads g).map some
  have incl (x : Option N) (s : List F) (h : Productive g x s) : x ∈ states := by
    cases x with
    | none => exact List.mem_cons_self
    | some x =>
      obtain ⟨_,d⟩ := h
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (head_mem g (x := x) d))
  refine ⟨states.flatMap fun x => states.flatMap fun y =>
    (profiles g).map fun p => (x,y,p),?_⟩
  intro s x y hx hy
  exact List.mem_flatMap.mpr ⟨x,incl x s hx,List.mem_flatMap.mpr ⟨y,incl y s hy,
    List.mem_map.mpr ⟨_,profile_mem g m s,rfl⟩⟩⟩

end CM.IG.Smith
