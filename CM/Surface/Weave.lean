import CM.Surface.Outline

/-!
# Interleave the original input with the tree and definition events

The span finder supplies offsets only. The tree specifies every event,
including its label and nesting. The three projection theorems hold
for *any* offsets, so neither lower bound depends on a choice between
equivalent endpoint conventions.
-/
namespace CM.Surface

abbrev Placed := Nat × Tag
abbrev Positions := List Span × List Span

private def putTree (es : List Edge) (ss : List Span) (ends : List Nat)
    (acc : List Placed) : List Placed :=
  match es with
  | [] => acc.reverse
  | e :: rest =>
    if e.1 then
      let s := ss.headD default
      putTree rest ss.tail (s.stop :: ends) ((s.start, .inr e) :: acc)
    else
      putTree rest ss ends.tail ((ends.headD 0, .inr e) :: acc)

private def putDefs (ds : Whole.References.Tape) (ss : List Span) (acc : List Placed) :
    List Placed :=
  match ds with
  | [] => acc.reverse
  | _ :: rest =>
    let s := ss.headD default
    putDefs rest ss.tail ((s.stop,.inl false) :: (s.start,.inl true) :: acc)

/-- Tree events precede a definition opening at the same offset.
A definition closing precedes an enclosing block's close. -/
private def first (a b : Placed) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && b.2 == .inl true)

def schedule (d : Document) (pos : Positions) : List Placed :=
  (putTree (outline d.trees) pos.2 [] []).merge (putDefs d.definitions pos.1 []) first

private def weave (i : Nat) (xs : Chars) (steps : List Placed) (acc : Word) : Word :=
  match steps with
  | [] => acc.reverseAux (xs.map Sum.inl)
  | (j,t) :: ts =>
    let n := j-i
    let chunk : Word := (xs.take n).map Sum.inl
    weave (i+n) (xs.drop n) ts (.inr t :: chunk.reverseAux acc)

def encode (xs : Chars) (d : Document) (pos : Positions) : Word :=
  weave 0 xs (schedule d pos) []

private theorem put_tree {A : Type} (f : Tag → Option A) (es : List Edge)
    (ss : List Span) (ends : List Nat) (acc : List Placed) :
    (putTree es ss ends acc).filterMap (fun p => f p.2) =
      acc.reverse.filterMap (fun p => f p.2) ++ es.filterMap (fun e => f (.inr e)) := by
  induction es generalizing ss ends acc with
  | nil => simp [putTree]
  | cons e es ih =>
    rw [putTree]
    split <;> simp only [ih,List.reverse_cons,List.filterMap_append,List.append_assoc]
      <;> cases h : f (.inr e) <;> simp [h]

private theorem put_defs {A : Type} (f : Tag → Option A) (ds : Whole.References.Tape)
    (ss : List Span) (acc : List Placed) :
    (putDefs ds ss acc).filterMap (fun p => f p.2) =
      acc.reverse.filterMap (fun p => f p.2) ++
        (ds.flatMap fun _ => [true,false]).filterMap (fun b => f (.inl b)) := by
  induction ds generalizing ss acc with
  | nil => simp [putDefs]
  | cons a ds ih =>
    rw [putDefs]
    simp only [ih,List.reverse_cons,List.filterMap_append,List.append_assoc,
      List.flatMap_cons]
    cases ht : f (.inl true) <;> cases hf : f (.inl false) <;> simp [ht,hf]

private theorem filter_merge {A : Type} (f : Placed → Option A) (xs ys : List Placed)
    (h : xs.filterMap f = [] ∨ ys.filterMap f = []) :
    (xs.merge ys first).filterMap f = xs.filterMap f ++ ys.filterMap f := by
  induction xs,ys using List.merge.induct first with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys e ih =>
    rw [List.merge,if_pos e]
    have h' : xs.filterMap f = [] ∨ (y :: ys).filterMap f = [] := by
      rcases h with h|h
      · left
        cases hfx : f x <;> simp only [List.filterMap_cons,hfx,reduceCtorEq] at h
        exact h
      · exact .inr h
    cases hfx : f x <;> simp [hfx,ih h']
  | case4 x xs y ys e ih =>
    rw [List.merge,if_neg e]
    rcases h with h|h
    · cases hfy : f y <;> simp [hfy,ih (.inl h),h]
    · cases hfy : f y <;> simp only [List.filterMap_cons,hfy,reduceCtorEq] at h
      simp [hfy,ih (.inr h)]

private theorem project_weave {A : Type} (f : Letter → Option A) (i : Nat)
    (xs : Chars) (steps : List Placed) (acc : Word)
    (sep : (∀ c, f (.inl c) = none) ∨ (∀ t, f (.inr t) = none)) :
    (weave i xs steps acc).filterMap f = acc.reverse.filterMap f ++
      (xs.map Sum.inl).filterMap f ++ steps.filterMap (fun p => f (.inr p.2)) := by
  induction steps generalizing i xs acc with
  | nil => simp [weave,List.reverseAux_eq]
  | cons a steps ih =>
    obtain ⟨j,t⟩ := a
    let n := j-i
    have chunks : ((xs.take n).map Sum.inl).filterMap f ++
        ((xs.drop n).map Sum.inl).filterMap f = (xs.map Sum.inl).filterMap f := by
      rw [← List.filterMap_append,← List.map_append,List.take_append_drop]
    rw [weave,ih]
    simp only [List.reverseAux_eq,List.reverse_cons,List.reverse_append,List.reverse_reverse,
      List.filterMap_append,List.append_assoc]
    rcases sep with h|h
    · have blank (u : Chars) : (u.map (Sum.inl : Char → Letter)).filterMap f = [] := by
        induction u <;> simp_all
      cases ht : f (.inr t) <;> simp only [blank,ht,List.filterMap_cons,List.filterMap_nil,List.nil_append,List.cons_append]
    · simp only [List.filterMap_cons,h,List.filterMap_nil,List.nil_append]
      rw [← chunks]
      simp [n,List.append_assoc]

theorem erase (xs : Chars) (d : Document) (pos : Positions) :
    source (encode xs d pos) = xs := by
  rw [source,encode,project_weave _ _ _ _ _ (.inr (fun _ => rfl))]
  have left (cs : Chars) : (cs.map (Sum.inl : Char → Letter)).filterMap Sum.getLeft? = cs := by
    induction cs <;> simp_all
  have right (ts : List Placed) :
      ts.filterMap (fun p => (Sum.inr p.2 : Letter).getLeft?) = [] := by
    induction ts <;> simp_all
  rw [left,right,List.append_nil]
  rfl

private theorem track {A : Type} (f : Tag → Option A)
    (xs : Chars) (d : Document) (pos : Positions)
    (h : (∀ e, f (.inr e) = none) ∨ (∀ b, f (.inl b) = none)) :
    (encode xs d pos).filterMap (fun t => t.getRight?.bind f) =
      (outline d.trees).filterMap (fun e => f (.inr e)) ++
        (defTrack d).filterMap (fun b => f (.inl b)) := by
  have blank (u : Chars) :
      (u.map (Sum.inl : Char → Letter)).filterMap (fun t => t.getRight?.bind f) = [] := by
    induction u <;> simp_all
  rw [encode,project_weave _ _ _ _ _ (.inl (fun _ => rfl)),blank]
  change (schedule d pos).filterMap (fun t => f t.2) = _
  rw [schedule,filter_merge,put_tree,put_defs]
  · rfl
  · rw [put_tree,put_defs]
    rcases h with h|h
    · left; simp [h]
    · right; simp [h]

theorem events_encode (xs : Chars) (d : Document) (pos : Positions) :
    events (encode xs d pos) = outline d.trees := by
  have proj : event = fun t => t.getRight?.bind Sum.getRight? := by
    funext t; rcases t with _ | (_|_) <;> rfl
  rw [events,proj,track _ _ _ _ (.inr (fun _ => rfl))]
  simp

theorem bindings_encode (xs : Chars) (d : Document) (pos : Positions) :
    bindings (encode xs d pos) = defTrack d := by
  have proj : binding = fun t => t.getRight?.bind Sum.getLeft? := by
    funext t; rcases t with _ | (_|_) <;> rfl
  rw [bindings,proj,track _ _ _ _ (.inl (fun _ => rfl))]
  simp

end CM.Surface
