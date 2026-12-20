import CM.Sync.Choices.Count

/-!
# Equal morphic images with a fixed sequence of runs

The two images may advance at different speeds. To remove a leading run
we annotate each input position with two bits indicating whether that
run is still being read in each image. These bits are uniquely determined
by the prefix. Each ordinary grammar can therefore compute them separately.
-/
namespace CM.Meet.Runs
open IG PEG.Finite

section Relabel
variable {A Q : Type} (step : Q → A → Q)

private def tag : Q → List A → List (A × Q)
  | _, [] => []
  | q, a :: w => (a,q) :: tag (step q a) w

private def erase (a : A × Q) := [a.1]

private theorem recover (q : Q) (w : List A) : (tag step q w).flatMap erase = w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rw [tag,List.flatMap_cons,ih]; rfl

variable [DecidableEq Q] (states : Domain Q) (start : Q)

private def observer : Whole.Lower.Observer (A × Q) (Option Q) where
  states := states.opt.values
  all := states.opt.all
  start := some start
  step q x := if q = some x.2 then some (step x.2 x.1) else none
  accept q := q ≠ none

private theorem tag_spec (w : List (A × Q)) (q : Q) :
    w.foldl (observer step states start).step (some q) ≠ none ↔
      w = tag step q (w.flatMap erase) := by
  have dead (u : List (A × Q)) :
      u.foldl (observer step states start).step none = none := by
    induction u with
    | nil => rfl
    | cons a u ih => exact ih
  induction w generalizing q with
  | nil => simp [tag]
  | cons x w ih =>
    obtain ⟨a,r⟩ := x
    rw [List.foldl_cons,List.flatMap_cons]
    change w.foldl _ (if some q = some r then some (step r a) else none) ≠ none ↔
      (a,r) :: w = tag step q (a :: w.flatMap erase)
    by_cases h : q = r
    · subst r; simp [tag,ih]
    · simp [tag,h,Ne.symm h,dead]

include states

private theorem pull_one {L : Lang (A × Q)} (h : Indexed L) :
    Indexed (fun w => L (tag step start w)) := by
  obtain ⟨N,F,g,e⟩ := (h.filter (observer step states start).guard).emit erase
  refine ⟨N,F,g,fun w => ?_⟩
  have marked (u : List (A × Q)) :
      (observer step states start).guard.run u = true ↔
      u = tag step start (u.flatMap erase) :=
    ((observer step states start).guard_iff _).trans (tag_spec step states start _ _)
  simp only [e,marked]
  constructor
  · rintro ⟨u,⟨hu,t⟩,rfl⟩
    exact t ▸ hu
  · intro hw
    exact ⟨_,⟨hw,by rw [recover]⟩,recover _ _ _⟩

private theorem pull {L : Lang (A × Q)} (h : FiniteMeet L) :
    FiniteMeet (fun w => L (tag step start w)) := by
  obtain ⟨ps,hp,e⟩ := h
  refine ⟨ps.map (fun p w => p (tag step start w)),?_,?_⟩
  · intro p m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact pull_one step states start (hp q hq)
  · intro w; simp [e]
end Relabel

/-- Greedily consume maximal runs of the listed characters. A run
may be empty, so the pattern `['a','b','a']` describes a* b* a*. -/
def bounded : Chars → Chars → Prop
  | [], xs => xs = []
  | c :: cs, xs => bounded cs (xs.dropWhile (· == c))

private abbrev Flags := Bool × Bool

private def bits : Domain Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

variable {A : Type} (u v : A → Chars) (c : Char)

private def before (b : Bool) (xs : Chars) :=
  if b then xs.takeWhile (· == c) else []

private def rest (b : Bool) (xs : Chars) :=
  if b then xs.dropWhile (· == c) else xs

private def advance (b : Bool) (xs : Chars) :=
  b && (xs.dropWhile (· == c)).isEmpty

private def step (q : Flags) (a : A) : Flags :=
  (advance c q.1 (u a),advance c q.2 (v a))

private theorem rest_append (b : Bool) (xs ys : Chars) :
    rest c b (xs ++ ys) = rest c b xs ++ rest c (advance c b xs) ys := by
  cases b with
  | false => rfl
  | true =>
    simp only [rest,advance,Bool.true_and,↓reduceIte,List.dropWhile_append]
    split
    · rename_i e; rw [List.isEmpty_iff.mp e]; rfl
    · rfl

private theorem before_append (b : Bool) (xs ys : Chars) :
    before c b (xs ++ ys) = before c b xs ++ before c (advance c b xs) ys := by
  cases b with
  | false => rfl
  | true =>
    have cut := List.takeWhile_append_dropWhile (p := (· == c)) (l := xs)
    have len := congrArg List.length cut
    rw [List.length_append] at len
    simp only [before,advance,Bool.true_and,↓reduceIte,List.takeWhile_append]
    by_cases h : xs.dropWhile (· == c) = []
    · rw [h,List.append_nil] at cut
      simp [h,cut]
    · have ne : (xs.takeWhile (· == c)).length ≠ xs.length := by
        have := List.length_pos_iff.mpr h
        omega
      simp [ne,List.isEmpty_iff,h]

private theorem split_images (w : List A) (q : Flags) :
    let z := tag (step u v c) q w
    z.flatMap (fun a => rest c a.2.1 (u a.1)) = rest c q.1 (w.flatMap u) ∧
    z.flatMap (fun a => rest c a.2.2 (v a.1)) = rest c q.2 (w.flatMap v) ∧
    (z.map (fun a => (before c a.2.1 (u a.1)).length)).sum =
      (before c q.1 (w.flatMap u)).length ∧
    (z.map (fun a => (before c a.2.2 (v a.1)).length)).sum =
      (before c q.2 (w.flatMap v)).length := by
  induction w generalizing q with
  | nil => rcases q with ⟨_|_,_|_⟩ <;> simp [tag,rest,before]
  | cons a w ih =>
    obtain ⟨r,s,f,g⟩ := ih (step u v c q a)
    simp only [tag,List.flatMap_cons,List.map_cons,List.sum_cons,r,s,f,g,
      rest_append,before_append,List.length_append]
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem same (xs ys : Chars) :
    xs = ys ↔ (xs.takeWhile (· == c)).length = (ys.takeWhile (· == c)).length ∧
      xs.dropWhile (· == c) = ys.dropWhile (· == c) := by
  have cut (ts : Chars) : List.replicate (ts.takeWhile (· == c)).length c ++
      ts.dropWhile (· == c) = ts := by
    have e : ts.takeWhile (· == c) = List.replicate (ts.takeWhile (· == c)).length c :=
      List.eq_replicate_iff.mpr ⟨rfl,fun b h => beq_iff_eq.mp
        (List.all_eq_true.mp List.all_takeWhile b h)⟩
    rw [← e,List.takeWhile_append_dropWhile]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨len,e⟩
    have h := cut xs
    rw [len,e,cut] at h
    exact h.symm

/-- Each additional run needs one more independent length comparison.
Only the fixed pattern determines the number of factors. -/
theorem equalizer (d : Domain A) (pattern : Chars) :
    FiniteMeet (fun w => bounded pattern (w.flatMap u) ∧ w.flatMap u = w.flatMap v) := by
  induction pattern generalizing A with
  | nil =>
    have len (w : List A) :
        (w.map (fun a => (u a).length + (v a).length)).sum =
        (w.flatMap u).length + (w.flatMap v).length := by
      induction w with
      | nil => rfl
      | cons a w ih => simp [ih]; omega
    have zero (w : List A) : (w.map (fun _ => 0 : A → Nat)).sum = 0 := by
      induction w <;> simp_all
    have h := Sync.Choices.count_indexed d
      (fun a => (u a).length + (v a).length) (fun _ => 0)
    obtain ⟨N,F,g,e⟩ := h
    apply Indexed.finiteMeet
    refine ⟨N,F,g,fun w => ?_⟩
    simp only [e,len,zero,bounded,Nat.add_eq_zero_iff,List.length_eq_zero_iff]
    constructor
    · rintro ⟨x,y⟩; exact ⟨x,x.trans y.symm⟩
    · rintro ⟨x,y⟩; exact ⟨x,y.symm.trans x⟩
  | cons b bs ih =>
    let a := d.prod (bits.prod bits)
    let left (z : A × Flags) := rest b z.2.1 (u z.1)
    let right (z : A × Flags) := rest b z.2.2 (v z.1)
    have head := Sync.Choices.count_indexed a
      (fun z => (before b z.2.1 (u z.1)).length)
      (fun z => (before b z.2.2 (v z.1)).length)
    have tail := ih left right a
    obtain ⟨ps,hp,e⟩ := pull (step u v b) (bits.prod bits) (true,true)
      (head.finiteMeet.inter tail)
    refine ⟨ps,hp,fun w => ?_⟩
    obtain ⟨r,s,f,g⟩ := split_images u v b w (true,true)
    simp only [← e,left,right,r,s,f,g]
    simp only [rest,before,bounded,↓reduceIte]
    rw [same b (w.flatMap u) (w.flatMap v),and_left_comm]

end CM.Meet.Runs
