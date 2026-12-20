import CM.Whole.Direct
import CM.Whole.Filter
import CM.Ext.Language

/-!
# A regular restriction for two inline links and one definition

Temporarily mark the fixed parentheses around the inline destinations as
braces. This distinguishes them from data parentheses under a letterwise
homomorphism. The regular test imposes no balance or equality constraints.
-/
namespace CM.Whole.Direct
open IG.Probe

private def chunk (a : Char) (ts : Chars) (p : IG.Probe Char Bool) :=
  skipping paren (requirePrefix (a :: ts) p)

private theorem chunk_iff (a : Char) (ha : paren a = false) (ts : Chars)
    (p : IG.Probe Char Bool) (xs : Chars) :
    (chunk a ts p).run xs = true ↔
      ∃ w z, Parens w ∧ xs = w ++ ((a :: ts) ++ z) ∧ p.run z = true := by
  change (requirePrefix (a :: ts) p).run (xs.dropWhile paren) = true ↔ _
  rw [prefix_iff]
  constructor
  · rintro ⟨z,h,hz⟩
    refine ⟨xs.takeWhile paren,z,?_,?_,hz⟩
    · intro c hc
      have ok := List.all_eq_true.mp (List.all_takeWhile (l := xs) (p := paren)) c hc
      simpa [paren] using ok
    · rw [← h,List.takeWhile_append_dropWhile]
  · rintro ⟨w,z,hw,rfl,hz⟩
    refine ⟨z,?_,hz⟩
    induction w with
    | nil => simp [List.dropWhile_cons,ha]
    | cons c w ih =>
      have ok : paren c = true := by simpa [paren] using hw c (by simp)
      rw [List.cons_append,List.dropWhile_cons,if_pos ok]
      exact ih (fun d hd => hw d (by simp [hd]))

private def gate : IG.Probe Char Bool :=
  requirePrefix "[x]: p".toList <|
  chunk '\n' "\n[x]{<p".toList <|
  chunk '>' "}[x]{<p".toList <|
  chunk '>' "}".toList done

private def marked (w u v : Chars) : Chars :=
  "[x]: p".toList ++ w ++ "\n\n[x]{<p".toList ++ u ++ ">}[x]{<p".toList ++ v ++ ">}".toList

private theorem gate_iff (xs : Chars) :
    gate.run xs = true ↔ ∃ w u v, Parens w ∧ Parens u ∧ Parens v ∧ xs = marked w u v := by
  simp only [gate,prefix_iff,chunk_iff '\n' (by decide),chunk_iff '>' (by decide),
    done,List.isEmpty_iff]
  constructor
  · rintro ⟨_,rfl,w,_,pw,rfl,u,_,pu,rfl,v,_,pv,rfl,rfl⟩
    exact ⟨w,u,v,pw,pu,pv,by simp only [marked,List.append_assoc,List.append_nil]; rfl⟩
  · rintro ⟨w,u,v,pw,pu,pv,rfl⟩
    refine ⟨_,?_,w,_,pw,rfl,u,_,pu,rfl,v,[],pv,rfl,rfl⟩
    simp only [marked,List.append_assoc,List.append_nil]
    rfl

private def restore (c : Char) := if c == '{' then '(' else if c == '}' then ')' else c
private def output (c : Char) := if paren c then [c] else if c == '<' then ['#'] else []

private theorem preserve {w : Chars} (pw : Parens w) :
    w.map restore = w ∧ w.flatMap output = w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons c w ih =>
    obtain ⟨hm,hf⟩ := ih (fun d hd => pw d (by simp [hd]))
    rw [List.map_cons,hm,List.flatMap_cons,hf]
    rcases pw c (by simp) with rfl | rfl <;> exact ⟨rfl,rfl⟩

private theorem marked_map {w u v : Chars} (pw : Parens w) (pu : Parens u) (pv : Parens v) :
    (marked w u v).map restore = (source w u v).toList := by
  simp only [marked,source,definition,uses,after,List.map_append,(preserve pw).1,
    (preserve pu).1,(preserve pv).1,List.append_assoc]
  rfl

private theorem marked_output {w u v : Chars} (pw : Parens w) (pu : Parens u) (pv : Parens v) :
    (marked w u v).flatMap output = w ++ '#' :: (u ++ '#' :: v) := by
  simp only [marked,List.flatMap_append,(preserve pw).2,(preserve pu).2,(preserve pv).2,
    List.append_assoc,show ">}".toList.flatMap output = [] from rfl,List.append_nil]
  rfl

theorem reduce {L : Chars → Prop} (h : IG.Indexed L) :
    IG.Indexed (fun t => ∃ w u v : Chars, Parens w ∧ Parens u ∧ Parens v ∧
      L (source w u v).toList ∧ t = w ++ '#' :: (u ++ '#' :: v)) := by
  have markedL := h.preimage ⟨IG.Classes.chars,IG.Classes.mem_chars⟩ restore
  obtain ⟨N,F,g,hg⟩ := (markedL.filter gate).emit output
  refine ⟨N,F,g,fun t => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨x,⟨hx,ok⟩,e⟩
    obtain ⟨w,u,v,pw,pu,pv,rfl⟩ := (gate_iff x).mp ok
    rw [marked_map pw pu pv] at hx
    exact ⟨w,u,v,pw,pu,pv,hx,e.symm.trans (marked_output pw pu pv)⟩
  · rintro ⟨w,u,v,pw,pu,pv,hl,rfl⟩
    exact ⟨marked w u v,⟨by rw [marked_map pw pu pv]; exact hl,
      (gate_iff _).mpr ⟨w,u,v,pw,pu,pv,rfl⟩⟩,marked_output pw pu pv⟩

end CM.Whole.Direct
