import CM.Ext.Nearest
import CM.InlineProof

/-!
# Scope of the delimiter abstraction

The two-marker hypothesis holds for all runs introduced by a scanner
step and is preserved by every repeated reduction and every bracket
boundary. The runtime can therefore invoke the finite test on each
visited stack without changing the representation of that stack.
-/
namespace CM.ExtDelim
open InlineGrammar

theorem valid_empty : Valid [] := by intro _ h; contradiction

theorem Valid.node {xs : Stack} (h : Valid xs) (v : Inline) : Valid (.node v :: xs) := by
  intro a ha
  exact h a (by simpa using ha)

theorem Valid.run {xs : Stack} (h : Valid xs) {d : Delim} (hd : Legal d) :
    Valid (.run d :: xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with eq | mem
  · cases eq; exact hd
  · exact h a mem

theorem Valid.drop {xs : Stack} (h : Valid xs) (n : Nat) : Valid (xs.drop n) :=
  fun a ha => h a (List.mem_of_mem_drop ha)

theorem Valid.take {xs : Stack} (h : Valid xs) (n : Nat) : Valid (xs.take n) :=
  fun a ha => h a (List.mem_of_mem_take ha)

theorem Valid.reverse {xs : Stack} (h : Valid xs) : Valid xs.reverse :=
  fun a ha => h a (List.mem_reverse.mp ha)

theorem step_valid {s t : State} (h : derive productions s = some t)
    (hs : Valid s.items) : Valid t.items := by
  obtain ⟨before,r,after,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have hr : r ∈ productions := by rw [eq]; simp
  simp only [productions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change escapeRule s = some t at hit
    unfold escapeRule at hit
    split at hit
    · split at hit
      · cases hit; exact hs.node _
      · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
        cases e; exact hs.node _
    · contradiction
  · change entityRule s = some t at hit
    unfold entityRule at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change codeRule s = some t at hit
    unfold codeRule at hit
    split at hit
    · split at hit
      split at hit <;> cases hit <;> exact hs.node _
    · contradiction
  · change autoRule s = some t at hit
    unfold autoRule at hit
    split at hit
    · obtain ⟨⟨_,_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change htmlRule s = some t at hit
    unfold htmlRule at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · obtain ⟨d,eq,hd⟩ := delimiterRule_legal hit
    rw [eq]
    exact hs.run hd
  · change openBracket true s = some t at hit
    unfold openBracket at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change openBracket false s = some t at hit
    unfold openBracket at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change closeBracket s = some t at hit
    unfold closeBracket at hit
    split at hit
    · split at hit
      · dsimp only at hit
        split at hit
        · cases hit; exact hs.node _
        · split at hit
          · cases hit; exact (hs.drop _).node _
          · cases hit; exact hs.node _
      · contradiction
    · contradiction
  · change breakRule s = some t at hit
    unfold breakRule at hit
    split at hit
    split at hit
    · cases hit; exact hs.node _
    · contradiction
  · change textRule s = some t at hit
    unfold textRule at hit
    split at hit
    · cases hit; exact hs.node _
    · contradiction

theorem derives_valid {s t : State} (d : InlineGrammar.Derives s t)
    (hs : Valid s.items) : Valid t.items := by
  induction d with
  | done => exact hs
  | step h _ ih => exact ih (step_valid (first_iff.mp h) hs)

theorem scan_valid (refs : Refs) (src : String) :
    Valid (scan src.length {refs,rest := src.toList}).items :=
  derives_valid (scan_derives (Nat.le_refl _)) valid_empty

private theorem nearest_valid {c a : Delim} {xs post : Stack} {out : List Inline}
    (hc : Legal c) (hx : Valid xs) (h : nearest c [] xs = some (a,out,post)) :
    Legal a ∧ Valid post := by
  obtain ⟨pre,rfl,_,_⟩ := nearest_complete hc hx h
  exact ⟨hx a (by simp),fun b hb => hx b (by simp [hb])⟩

theorem closeRun_valid (xs : Stack) (c : Delim) (hx : Valid xs) (hc : Legal c) :
    Valid (closeRun xs c) := by
  induction xs, c using closeRun.induct with
  | case1 s d h => rw [closeRun,h]; exact hx.run hc
  | case2 s d op body rest h e => rw [closeRun,h]; simp only [e]; exact hx.run hc
  | case3 s d op body rest h double e n leftovers newer lt ih =>
    obtain ⟨ho,hr⟩ := nearest_valid hc hx h
    rw [closeRun,h]
    simp only [e]
    cases double <;> simp only [newer,leftovers,n,Bool.false_eq_true,↓reduceDIte,↓reduceIte] at lt ih ⊢
    all_goals
      rw [if_pos lt]
      apply ih _ (residual_legal hc _)
      apply Valid.node
      split
      · exact hr.run (residual_legal ho _)
      · exact hr
  | case4 s d op body rest h double e n le =>
    obtain ⟨ho,hr⟩ := nearest_valid hc hx h
    rw [closeRun,h]
    simp only [e]
    cases double <;> simp only [n,Bool.false_eq_true,↓reduceDIte,↓reduceIte] at le ⊢
    all_goals
      rw [if_neg le]
      apply Valid.node
      split
      · exact hr.run (residual_legal ho _)
      · exact hr

theorem reduce_valid (xs acc : Stack) (hx : Valid xs) (ha : Valid acc) :
    Valid (xs.foldl reduceItem acc) := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih _ (valid_tail hx)
    cases x with
    | node v => exact ha.node v
    | run c =>
      have hc := hx c (by simp)
      rw [reduceItem]
      split
      · exact closeRun_valid acc c ha hc
      · exact ha.run hc

theorem scan_reduce_valid (refs : Refs) (src : String) :
    Valid ((scan src.length {refs,rest := src.toList}).items.reverse.foldl reduceItem []) :=
  reduce_valid _ _ (scan_valid refs src).reverse valid_empty

end CM.ExtDelim
