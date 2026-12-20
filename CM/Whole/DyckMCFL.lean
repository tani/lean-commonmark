import CM.Whole.Restrict

/-!
# The three-copy obstruction itself has a linear fan-out-three grammar

The daughters always produce triples of identical words. Each rule still
uses each input slot exactly once. This explains why the proof excluding
MCFLs for the whole graph uses a different observation.
-/
namespace CM.Whole.TripleGrammar
open Linearization

private def left : Daughter := ⟨1,[0,1,2]⟩
private def right : Daughter := ⟨1,[3,4,5]⟩

private def finish : Production Char where
  lhs := 0
  daughters := [left]
  output := [[.inl 0,.inr ['#'],.inl 1,.inr ['#'],.inl 2]]
  linear := ⟨by decide,[],by decide⟩

private def empty : Production Char where
  lhs := 1
  daughters := []
  output := [[],[],[]]
  linear := ⟨by decide,[],by decide⟩

private def pair (i j : Nat) : List (Atom Char) :=
  [.inr ['('],.inl i,.inr [')'],.inl j]

private def nest : Production Char where
  lhs := 1
  daughters := [left,right]
  output := [pair 0 3,pair 1 4,pair 2 5]
  linear := ⟨by decide,[],by decide⟩

def grammar : Grammar Char := ⟨0,[finish,empty,nest]⟩

theorem arities : grammar.rules.map (fun r => r.output.length) = [1,3,3] := rfl

private def row (x y : Chars) : Chars := '(' :: (x ++ ')' :: y)

private theorem finish_out (v : Val Char) :
    finish.output.map (fun r => r.flatMap (eval v)) = [v 0 ++ '#' :: (v 1 ++ '#' :: v 2)] := by
  simp [finish,eval]

private theorem nest_out (v : Val Char) :
    nest.output.map (fun r => r.flatMap (eval v)) =
      [row (v 0) (v 3),row (v 1) (v 4),row (v 2) (v 5)] := by
  simp [nest,pair,eval,row]

private theorem complete {w : Chars} (hw : DyckTree w) :
    grammar.Derives 1 [w,w,w] := by
  induction hw with
  | nil =>
    exact .rule (p := empty) (fun _ => []) (by simp [grammar]) (by simp [empty])
  | @node u v _ _ hu hv =>
    let a : Val Char := fun i => if i < 3 then u else v
    have e : grammar.Derives nest.lhs (nest.output.map fun r => r.flatMap (eval a)) := by
      refine .rule a (by simp [grammar]) ?_
      intro d hd
      simp only [nest,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · exact hu
      · exact hv
    rw [nest_out] at e
    exact e

private theorem sound {n : Nat} {ws : MCFG.Tuple Char} (h : grammar.Derives n ws) :
    ∃ w, DyckTree w ∧ ws = if n = 0 then [triple w] else [w,w,w] := by
  induction h with
  | @rule p v mem _ ih =>
    simp only [grammar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · obtain ⟨u,hu,e⟩ := ih left (by simp [finish])
      change [v 0,v 1,v 2] = [u,u,u] at e
      obtain ⟨e0,e1,e2⟩ := (show v 0 = u ∧ v 1 = u ∧ v 2 = u by simpa using e)
      exact ⟨u,hu,by rw [finish_out,e0,e1,e2]; rfl⟩
    · exact ⟨[],.nil,rfl⟩
    · obtain ⟨u,hu,e⟩ := ih left (by simp [nest])
      obtain ⟨w,hw,f⟩ := ih right (by simp [nest])
      change [v 0,v 1,v 2] = [u,u,u] at e
      change [v 3,v 4,v 5] = [w,w,w] at f
      obtain ⟨e0,e1,e2⟩ := (show v 0 = u ∧ v 1 = u ∧ v 2 = u by simpa using e)
      obtain ⟨e3,e4,e5⟩ := (show v 3 = w ∧ v 4 = w ∧ v 5 = w by simpa using f)
      exact ⟨row u w, .node hu hw,by rw [nest_out,e0,e1,e2,e3,e4,e5]; rfl⟩

theorem generates_iff (xs : Chars) : grammar.Generates xs ↔ copies xs := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := sound h
    change [xs] = [triple w] at e
    exact ⟨w,hw,(List.cons.inj e).1⟩
  · rintro ⟨w,hw,rfl⟩
    let a : Val Char := fun _ => w
    have e : grammar.Derives finish.lhs (finish.output.map fun r => r.flatMap (eval a)) := by
      refine .rule a (by simp [grammar]) ?_
      intro d hd
      simp only [finish,List.mem_singleton] at hd
      subst d
      exact complete hw
    rw [finish_out] at e
    exact e

theorem conventional : Lower.Conventional copies := ⟨grammar,generates_iff⟩
theorem mcfl : Lower.MCFL copies := conventional.mcfl

end CM.Whole.TripleGrammar
