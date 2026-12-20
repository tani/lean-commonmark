import CM.Surface.Interpret
import CM.MultiView

/-!
# The syntax decision for two tilde runs

There is exactly one LF and no trailing newline. The second run is a
closing fence if it is at least as wide as the opener. Otherwise the
literal body contains the second run followed by an implicit LF.
-/
namespace CM.Sync.Choices
open BlockGrammar Whole.References

private theorem feed (n : Nat) (rest line : Chars) (src : Source) :
    splitLines (ticks n ++ rest) line src =
      splitLines rest ((ticks n).reverse ++ line) src := by
  induction n generalizing line with
  | zero => simp [ticks]
  | succ n ih =>
    rw [show ticks (n+1) = '~' :: ticks n by simp [ticks,List.replicate_succ]]
    simp [splitLines,ih]

theorem fence_input (n m : Nat) (hm : 0 < m) :
    splitSource (normalize (String.mk (ticks n ++ ['\n'] ++ ticks m))) = #[ticks n,ticks m] := by
  have clean : ∀ c ∈ ticks n ++ ['\n'] ++ ticks m, c ≠ '\r' ∧ c ≠ '\x00' := by
    intro c h
    simp [ticks,List.mem_replicate] at h
    rcases h with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> decide
  rw [normalize_clean clean]
  change splitLines (ticks n ++ ['\n'] ++ ticks m) [] #[] = _
  rw [List.append_assoc,feed]
  change splitLines (ticks m) [] #[((ticks n).reverse ++ []).reverse] = _
  have last : splitLines (ticks m) [] #[ticks n] = #[ticks n,ticks m] := by
    have h := feed m [] [] #[ticks n]
    cases m with
    | zero => contradiction
    | succ m =>
      simp [ticks,List.replicate_succ,splitLines] at h
      simpa [ticks,List.replicate_succ,splitLines] using h
  simpa using last

private def content (n m : Nat) : String :=
  if n ≤ m then "" else String.mk (ticks m ++ ['\n'])

private theorem literal_pair (n m : Nat) :
    BlockGrammar.literal (.fence (fHeader n)) #[ticks n,ticks m] #[] 0 (fLine n) =
      (.code "" (content n m),2) := by
  have ht : "".trim = "" := by
    simp (config := {decide := true}) [String.trim,String.toSubstring,Substring.trim,
      Substring.takeWhileAux,Substring.takeRightWhileAux,Substring.toString,String.extract]
  have info : (fHeader n).info = "" := by simp [fHeader,ht]
  let b := literalBody (.fence (fHeader n)) #[ticks n,ticks m] #[] 0 (fLine n)
  change (Block.code (fHeader n).info (String.join (b 1 1 #[]).1.toList), (b 1 1 #[]).2) = _
  have closed : (fHeader n).closes ⟨(#[ticks n,ticks m] : Source)[1]!,0⟩ =
      decide (n ≤ m) := fence_closes n m
  unfold b
  rw [literal_step n _ 0 0,info]
  simp only [closed,decide_eq_true_eq,content]
  split <;> rfl

theorem dispatch_pair (n m : Nat) (hn : 3 ≤ n) :
    dispatch #[ticks n,ticks m] root ⟨{},0,[]⟩ =
      .advance ⟨({} : Sequence).add (some (.code "" (content n m))),2,[]⟩ := by
  have v : root.current #[ticks n,ticks m] 0 = ⟨fLine n, none⟩ := by rfl
  simp only [dispatch,show #[ticks n,ticks m].size = 2 from rfl,
    show ¬ (0 ≥ 2) by decide,Option.isSome_none,Bool.false_eq_true,↓reduceIte,v,
    fence_opens n hn,emit,show root.path = #[] from rfl,literal_pair]

private theorem extract_pair (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) :
    extract (normalize (String.mk (ticks n ++ ['\n'] ++ ticks m))) =
      ([.code "" (content n m)],[]) := by
  unfold extract
  simp only [fence_input n m hm,show #[ticks n,ticks m].size = 2 from rfl,walk,siblings]
  have e := dispatch_pair n m hn
  unfold root at e
  rw [e]
  rfl

theorem fence_parse_eq (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) :
    Surface.parse (String.mk (ticks n ++ ['\n'] ++ ticks m)) =
      ⟨[],[.code "" (if n ≤ m then "" else String.mk (ticks m ++ ['\n']))]⟩ := by
  simp only [Surface.parse,extract_pair n m hn hm,Surface.build,List.map_cons,List.map_nil,
    Surface.tree,content]

theorem fence_parse (n m : Nat) (hn : 3 ≤ n) (hm : n ≤ m) :
    Surface.parse (String.mk (ticks n ++ ['\n'] ++ ticks m)) = ⟨[],[.code "" ""]⟩ := by
  rw [fence_parse_eq n m hn (by omega),if_pos hm]

theorem fence_parse_short (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) (hlt : m < n) :
    Surface.parse (String.mk (ticks n ++ ['\n'] ++ ticks m)) =
      ⟨[],[.code "" (String.mk (ticks m ++ ['\n']))]⟩ := by
  rw [fence_parse_eq n m hn hm,if_neg (Nat.not_le.mpr hlt)]

theorem fence_parse_iff (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) :
    Surface.parse (String.mk (ticks n ++ ['\n'] ++ ticks m)) = ⟨[],[.code "" ""]⟩ ↔ n ≤ m := by
  refine ⟨fun h => ?_,fence_parse n m hn⟩
  by_cases le : n ≤ m
  · exact le
  rw [fence_parse_short n m hn hm (Nat.lt_of_not_ge le)] at h
  simp at h
  have impossible := congrArg String.length h
  simp at impossible

end CM.Sync.Choices
