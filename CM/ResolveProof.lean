import CM.PageIG

/-!
# Inline interpretation of successful page derivations

A successful indexed interpretation agrees with ordinary tree resolution
on the forest synthesized by the block derivation. This does not assume
that the reference block parser produced that forest.
-/
namespace CM.PageIG

private theorem gather_sound {α β : Type} {f : α → Option (β × Nat)} {g : α → β}
    (ok : ∀ {a b n}, f a = some (b,n) → g a = b)
    {xs : List α} {ys : List (β × Nat)} (h : xs.mapM f = some ys) :
    xs.map g = (gather ys).1 := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := Option.some.inj h
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨⟨b,n⟩, head, h⟩ := Option.bind_eq_some.mp h
    obtain ⟨tail, rest, h⟩ := Option.bind_eq_some.mp h
    obtain rfl := Option.some.inj h
    rw [List.map_cons, ok head, ih rest]
    rfl

/-- Each successful call, at any depth bound, resolves its block according
to the ordered inline semantics, including in nested quotes and lists. -/
theorem resolve_sound {refs : Refs} {d : Nat} {b : Block} {t : Tree} {n : Nat}
    (h : resolve refs d b = some (t,n)) :
    resolveBlock (inlines refs) b = t := by
  induction d generalizing b t n with
  | zero => contradiction
  | succ d ih =>
    cases b <;> rw [resolve] at h <;> rw [resolveBlock]
    case para =>
      obtain ⟨⟨xs,m⟩, inline, h⟩ := Option.bind_eq_some.mp h
      rw [(SpanIG.parse_sound inline).2]
      exact (Prod.mk.inj (Option.some.inj h)).1
    case heading =>
      obtain ⟨⟨xs,m⟩, inline, h⟩ := Option.bind_eq_some.mp h
      rw [(SpanIG.parse_sound inline).2]
      exact (Prod.mk.inj (Option.some.inj h)).1
    case code | raw | thematic =>
      exact (Prod.mk.inj (Option.some.inj h)).1
    case quote =>
      obtain ⟨pairs, children, h⟩ := Option.bind_eq_some.mp h
      rw [gather_sound ih children]
      exact (Prod.mk.inj (Option.some.inj h)).1
    case list =>
      obtain ⟨pairs, children, h⟩ := Option.bind_eq_some.mp h
      have items : ∀ {bs : List Block} {ts : List Tree} {m : Nat},
          (do return gather (← bs.mapM (resolve refs d))) = some (ts,m) →
          bs.map (resolveBlock (inlines refs)) = ts := by
        intro bs ts m success
        obtain ⟨ys, mapped, success⟩ := Option.bind_eq_some.mp success
        rw [gather_sound ih mapped]
        exact (Prod.mk.inj (Option.some.inj success)).1
      rw [gather_sound (g := fun bs => bs.map (resolveBlock (inlines refs))) items children]
      exact (Prod.mk.inj (Option.some.inj h)).1

/-- The document synthesized by the page analysis is the ordinary tree
resolution of the exact forest and references from the checked certificate. -/
theorem analyze_resolved {s : String} {doc : Document} {pageSteps spanSteps : Nat}
    (h : analyze s = some (doc, pageSteps, spanSteps)) :
    ∃ bs refs, execute (source s) (certificate (source s)) = some (bs,refs) ∧
      bs.map (resolveBlock (inlines refs)) = doc := by
  obtain ⟨⟨bs,refs⟩, checked, h⟩ := Option.bind_eq_some.mp h
  obtain ⟨pairs, mapped, h⟩ := Option.bind_eq_some.mp h
  refine ⟨bs,refs,checked,?_⟩
  rw [gather_sound resolve_sound mapped]
  exact (Prod.mk.inj (Option.some.inj h)).1

theorem parse_resolved {s : String} {doc : Document} (h : parse s = some doc) :
    ∃ bs refs, execute (source s) (certificate (source s)) = some (bs,refs) ∧
      bs.map (resolveBlock (inlines refs)) = doc := by
  unfold parse at h
  cases result : analyze s with
  | none => simp [result] at h
  | some x =>
    obtain ⟨doc', n, m⟩ := x
    simp [result] at h
    subst doc'
    exact analyze_resolved result

end CM.PageIG
