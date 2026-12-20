import CM.Whole.DirectInline
import CM.Whole.DirectFilter
import CM.Whole.Sharing

/-!
# A second obstruction from equality-based sharing

On a source with one definition and two *direct* links the two literal
targets need not agree. Requiring both to be stored as pointers to the
definition forces both equalities. The regular test below asks for one
fixed syntax tree. It neither compares characters nor checks parentheses.
-/
namespace CM.Whole.Direct
open IG Sharing

def pair : Document :=
  [.para [.link SharedSlice.pointer [.text "x"], .link SharedSlice.pointer [.text "x"]]]

def probe : Probe Sym Bool :=
  (Probe.requirePrefix (Event.tag Tag.doc :: blocks pair) .done).pull Sum.getRight?

theorem probe_iff (xs : Chars) (d : Document) :
    probe.run (encode xs d) = true ↔ d = pair := by
  have left (ys : Chars) :
      (ys.map (Sum.inl : Char → Sym)).filterMap Sum.getRight? = [] := by
    induction ys <;> simp_all
  have right (u : Tape) :
      (u.map (Sum.inr : Event → Sym)).filterMap Sum.getRight? = u := by
    induction u <;> simp_all
  change (Probe.requirePrefix (Event.tag Tag.doc :: blocks pair) .done).run
    ((encode xs d).filterMap Sum.getRight?) = true ↔ _
  rw [encode,List.filterMap_append,left,right,List.nil_append,Probe.prefix_iff]
  simp only [Probe.done,List.isEmpty_iff,exists_eq_right,List.append_nil,List.cons.injEq,true_and]
  simpa only [List.append_nil,and_true] using blocks_cancel d pair [] []

/-- This query covers all sources, before the regular template is imposed. -/
def selected (xs : Chars) : Prop :=
  forest (pack (dictionary xs)) (CM.parse (String.mk xs)) = pair

theorem indexed_selected (h : Indexed Sharing.language) : Indexed selected := by
  obtain ⟨_,_,g,hg⟩ := (h.filter probe).emit (fun t => (sourceLetter t).toList)
  have e (t : Word) : t.flatMap (fun a => (sourceLetter a).toList) = t.filterMap sourceLetter := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons,List.filterMap_cons,ih]
      cases sourceLetter a <;> rfl
  refine ⟨_,_,g,fun xs => ?_⟩
  rw [hg]
  simp only [e]
  constructor
  · rintro ⟨_,⟨⟨ys,rfl⟩,ok⟩,he⟩
    rw [write,project] at he
    subst ys
    exact (probe_iff ..).mp ok
  · intro ok
    exact ⟨_,⟨⟨xs,rfl⟩,(probe_iff ..).mpr ok⟩,project xs _⟩

private def table (w : Chars) := ({} : Refs).insertIfNew "x" (target w)

theorem pointer_iff (w u : Chars) :
    pack (table w) (target u) = SharedSlice.pointer ↔ u = w := by
  have key (k : String) (hk : k ∈ (table w).keys) : k = "x" := by
    symm
    simpa [Std.HashMap.mem_keys, table] using hk
  have eq : same (table w) (target u) "x" = true ↔ u = w := by
    rw [same_iff]
    simp [table,Std.HashMap.getElem?_insertIfNew,target,eq_comm]
  unfold pack
  cases h : (table w).keys.find? (same (table w) (target u)) with
  | some k =>
    have := key k (List.mem_of_find?_eq_some h)
    subst k
    exact iff_of_true rfl (eq.mp (List.find?_some h))
  | none =>
    refine iff_of_false ?_ ?_
    · intro bad
      have := congrArg (fun t : Target => t.title.toList) bad
      contradiction
    · intro sameWord
      have found : ((table w).keys.find? (same (table w) (target u))).isSome = true :=
        List.find?_isSome.mpr ⟨"x", by simp [Std.HashMap.mem_keys,table],eq.mpr sameWord⟩
      rw [h] at found
      contradiction

/-- The direct link fields range independently over *all* parenthesis
strings, including ill-balanced ones. Only the definition checks balance. -/
theorem selected_iff (w u v : Chars) (hw : Parens w) (hu : Parens u) (hv : Parens v) :
    selected (source w u v).toList ↔ DyckTree w ∧ u = w ∧ v = w := by
  change forest (pack (CM.blocks (normalize (source w u v))).2) (CM.parse (source w u v)) =
    pair ↔ _
  rw [CM.parse,Triplicate.direct_blocks w u v hw hu hv,← dyck_iff]
  by_cases h : Dyck w
  · rw [if_pos h]
    simp only [List.map_cons,List.map_nil,resolveBlock,inline_eq _ u v hu hv,forest,branch,nodes,
      node, pair,List.cons.injEq,Tree.para.injEq,Inline.link.injEq,true_and,and_true,h]
    exact and_congr (pointer_iff w u) (pointer_iff w v)
  · rw [if_neg h]
    simp [forest,pair,h]

/-- Mark the two syntactic parentheses of each explicit link, erase
them, and retain only the three runs and their two separators. -/
def image (t : Chars) : Prop :=
  ∃ w u v : Chars, Parens w ∧ Parens u ∧ Parens v ∧ selected (source w u v).toList ∧
    t = w ++ '#' :: (u ++ '#' :: v)

theorem image_eq : image = copies := by
  funext t
  apply propext
  constructor
  · rintro ⟨w,u,v,hw,hu,hv,ok,rfl⟩
    obtain ⟨hd,rfl,rfl⟩ := (selected_iff w u v hw hu hv).mp ok
    exact ⟨_,hd,rfl⟩
  · rintro ⟨w,hd,rfl⟩
    exact ⟨w,w,w,hd.parens,hd.parens,hd.parens,
      (selected_iff _ _ _ hd.parens hd.parens hd.parens).mpr ⟨hd,rfl,rfl⟩,rfl⟩

theorem indexed_implies_triple (h : Indexed Sharing.language) : Indexed copies := by
  rw [← image_eq]
  exact reduce (indexed_selected h)

theorem not_indexed_of_triple (external : ¬ Indexed copies) : ¬ Indexed Sharing.language :=
  fun h => external (indexed_implies_triple h)

end CM.Whole.Direct
