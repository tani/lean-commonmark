import CM.Lex

/-! Prefix consumption for the CommonMark lexical grammar. Every public
nonterminal below consumes a *proper* prefix, even after normalization,
entity decoding and synthesized attributes have changed the matched text. -/
namespace CM
open List

private theorem chosenRule {α β : Type} {rs : List (Rule α β)} {x : α} {y : β}
    (h : derive rs x = some y) : ∃ r ∈ rs, r.match? x = some y := by
  obtain ⟨l, r, t, eq, hit, _⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨r, by simp [eq], hit⟩

private theorem run_suffix {p : PEG} {xs n ys} (h : p.run xs = some (n, ys)) :
    ys <:+ xs := by
  rw [← (PEG.run_sound p h).2]
  exact List.drop_suffix _ _

private theorem capture_suffix {p : PEG} {xs v ys}
    (h : p.capture xs = some (v, ys)) : ys <:+ xs :=
  ⟨_, PEG.capture_partition h⟩

private theorem strict_tail {p : PEG} {xs ys} (h : p.tail? xs = some ys)
    (hw : p.width > 0) : ys <:+ xs ∧ ys.length < xs.length := by
  have := PEG.tail_bound h
  exact ⟨PEG.tail_suffix h, by omega⟩

private theorem progress_trans {xs ys zs : Chars} (h : zs <:+ ys)
    (k : ys <:+ xs ∧ ys.length < xs.length) : zs <:+ xs ∧ zs.length < xs.length :=
  ⟨h.trans k.1, Nat.lt_of_le_of_lt h.length_le k.2⟩

private theorem balanced_suffix {xs ys : Chars} {d i n slash}
    (h : Lex.balanced xs d i slash = some (n, ys)) : ys <:+ xs := by
  induction xs generalizing d i slash with
  | nil =>
    simp only [Lex.balanced] at h
    split at h
    · simp at h; simp [← h.2]
    · contradiction
  | cons c cs ih =>
    simp only [Lex.balanced] at h
    split at h
    · exact (ih h).trans (suffix_cons _ _)
    · split at h
      · split at h
        · simp at h; simp [← h.2]
        · contradiction
      · split at h
        · exact (ih h).trans (suffix_cons _ _)
        · split at h <;> exact (ih h).trans (suffix_cons _ _)

private theorem delimited_suffix {xs ys s l r p}
    (h : Lex.delimited l r p xs = some (s, ys)) : ys <:+ xs := by
  simp only [Lex.delimited, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, hl, _, _, hb, _, hr, _, rfl⟩ := h
  exact (PEG.tail_suffix hr).trans ((capture_suffix hb).trans (PEG.tail_suffix hl))

private theorem title_suffix {xs ys s} (h : Lex.title xs = some (s,ys)) : ys <:+ xs := by
  obtain ⟨r, hr, hit⟩ := chosenRule h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact delimited_suffix hit

private theorem destination_suffix {xs ys s}
    (h : Lex.destination xs = some (s,ys)) : ys <:+ xs := by
  obtain ⟨r, hr, hit⟩ := chosenRule h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact delimited_suffix hit
  · simp only [rule, Lex.bare, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨_, _, _, _, hb, _, _, _, rfl⟩ := hit
    exact balanced_suffix hb

private theorem finish_suffix {xs ys url ending t}
    (h : Lex.finish ending url xs = some (t,ys)) : ys <:+ xs := by
  obtain ⟨r, hr, hit⟩ := chosenRule h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    simp only [rule, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hit
  · obtain ⟨_, hg, _, _, ht, _, he, _, rfl⟩ := hit
    exact (PEG.tail_suffix he).trans ((title_suffix ht).trans (PEG.tail_suffix hg))
  · obtain ⟨_, he, _, rfl⟩ := hit
    exact PEG.tail_suffix he

theorem label_progress {xs ys : Chars} {v : String}
    (h : label xs = some (v,ys)) : ys <:+ xs ∧ ys.length < xs.length := by
  unfold label at h
  split at h
  · rename_i cs
    obtain ⟨⟨m, rest⟩, hr, hk⟩ := Option.bind_eq_some.mp h
    split at hk
    · rename_i n zs heq
      cases heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨_, _, _, _, _, rfl⟩ := hk
      exact progress_trans ((suffix_cons _ _).trans (run_suffix hr))
        ⟨suffix_cons _ _, Nat.lt_succ_self _⟩
    · contradiction
  · contradiction

theorem refDef_progress {xs ys : Chars} {v : String} {t : Target}
    (h : refDef xs = some (v,t,ys)) : ys <:+ xs ∧ ys.length < xs.length := by
  simp only [refDef, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, hs, _, _, hl, hk⟩ := h
  split at hk
  · rename_i key cs heq
    cases heq
    simp only [Option.bind_eq_some, Prod.exists, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨_, hg, _, _, hd, _, _, hf, _, _, rfl⟩ := hk
    have h₁ := (destination_suffix hd).trans (PEG.tail_suffix hg)
    have h₂ := ((finish_suffix hf).trans h₁).trans (suffix_cons ':' cs)
    have h₃ := progress_trans h₂ (label_progress hl)
    have h₄ := PEG.tail_suffix hs
    exact ⟨h₃.1.trans h₄, Nat.lt_of_lt_of_le h₃.2 h₄.length_le⟩
  · contradiction

theorem inlineTarget_progress {xs ys : Chars} {t : Target}
    (h : inlineTarget xs = some (t,ys)) : ys <:+ xs ∧ ys.length < xs.length := by
  unfold inlineTarget at h
  obtain ⟨cs, hp, hb⟩ := Option.bind_eq_some.mp h
  refine progress_trans ?_ (strict_tail hp (by decide))
  obtain ⟨r, hr, hit⟩ := chosenRule hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    simp only [rule, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hit
  · obtain ⟨_, hc, _, rfl⟩ := hit
    exact PEG.tail_suffix hc
  · obtain ⟨_, _, hd, hf⟩ := hit
    exact (finish_suffix hf).trans (destination_suffix hd)

private theorem capture_progress {p : PEG} {xs v ys}
    (h : p.capture xs = some (v, ys)) (hw : p.width > 0) :
    ys <:+ xs ∧ ys.length < xs.length := by
  have := PEG.capture_bound h
  exact ⟨capture_suffix h, by omega⟩

theorem rawHtml_progress {xs ys : Chars} {v : String}
    (h : rawHtml xs = some (v,ys)) : ys <:+ xs ∧ ys.length < xs.length := by
  obtain ⟨r, hr, hit⟩ := chosenRule h
  simp only [Lex.htmlRules, Lex.htmlAlternatives, IG.LexArm.rules, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact capture_progress hit (by decide)

theorem autolink_progress {xs ys : Chars} {t : Target} {v : String}
    (h : autolink xs = some (t,v,ys)) : ys <:+ xs ∧ ys.length < xs.length := by
  obtain ⟨r, hr, hit⟩ := chosenRule h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    simp only [rule, Lex.uri, Lex.email, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hit
  · obtain ⟨_, hp, _, _, hs, _, _, _, _, hb, _, he, _, _, rfl⟩ := hit
    exact progress_trans ((PEG.tail_suffix he).trans ((run_suffix hb).trans (run_suffix hs)))
      (strict_tail hp (by decide))
  · obtain ⟨_, hp, _, _, ha, _, he, hk⟩ := hit
    split at hk
    · simp only [Option.bind_eq_some, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨_, _, _, _, rfl⟩ := hk
      exact progress_trans ((PEG.tail_suffix he).trans (capture_suffix ha))
        (strict_tail hp (by decide))
    · contradiction

end CM
