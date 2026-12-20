import CM.Sync.Choices.Exact
import CM.Sync.Trace

/-!
# A restriction on stack checks for synchronous annotations

A track assigns a fixed list of stack operations to each input letter.
If both `uv` and `uvv` pass, then `v` balances when started on the empty
stack. The same operations leave any starting stack untouched, so `u`
must pass too. We use two lines of tildes to make the shorter word
noncanonical while preserving an arbitrary regular observation.

The two-run language itself is a finite intersection of indexed languages
by `CM.Sync.Choices.language_meet`. This argument rules out one restricted
way of constructing such an intersection.
-/

namespace CM.Sync.Trace
variable {F A : Type} [DecidableEq F]

private theorem finish {v : List (Action F)} {s : List F} (h : run s v = true)
    (t : List F) : run (s ++ t) v = t.isEmpty := by
  induction v generalizing s with
  | nil => simp [run] at h; simp [run,h]
  | cons a v ih =>
    cases a with
    | idle | push => rw [run] at h; rw [run]; exact ih h
    | pop b =>
      cases s with
      | nil => simp [run] at h
      | cons a s =>
        simp [run] at h
        obtain ⟨rfl,h⟩ := h
        simpa [run] using ih h

private theorem concat {u : List (Action F)} {s : List F} (h : run s u = true)
    (v : List (Action F)) : run s (u ++ v) = run [] v := by
  induction u generalizing s with
  | nil => simp [run] at h; simp [h]
  | cons a u ih =>
    cases a with
    | idle | push => rw [run] at h; rw [List.cons_append,run]; exact ih h
    | pop b =>
      cases s with
      | nil => simp [run] at h
      | cons a s =>
        simp [run] at h
        obtain ⟨rfl,h⟩ := h
        simpa [run] using ih h

private theorem erase {v : List (Action F)} (h : run [] v = true)
    (s : List F) (u : List (Action F)) : run s (u ++ v) = run s u := by
  induction u generalizing s with
  | nil => simpa [run] using finish h s
  | cons a u ih =>
    cases a with
    | pop b => cases s <;> simp [run,ih]
    | _ => simp [run,ih]

/-- Deleting one suffix preserves acceptance when both one and two
copies lead to acceptance from the same prefix. -/
theorem Track.shrink (c : Track A) (u v : List A)
    (h₁ : c.accept (u ++ v) = true) (h₂ : c.accept (u ++ v ++ v) = true) :
    c.accept u = true := by
  letI := c.dec
  simp only [Track.accept,List.flatMap_append] at h₁ h₂ ⊢
  rw [concat h₁] at h₂
  rwa [erase h₂] at h₁

end CM.Sync.Trace

namespace CM.Meet.Stacks
open Sync Sync.Choices Sync.Trace

private def doc : Surface.Document := ⟨[],[.code "" ""]⟩
private def packet : Packet :=
  (false,⟨TreeCodec.encode doc,by decide⟩)

/-- One header packet suffices for the code block with empty info and body. -/
private theorem packets_doc (k : Nat) :
    packets (k+1) doc = packet :: List.replicate k (default : Packet) := by
  have len : (TreeCodec.encode doc).length = 7 := by decide
  have aux (j : Nat) :
      (Pack.split 32 j ([] : List TreeCodec.Symbol)).map (false, ·) =
        List.replicate j (default : Packet) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Pack.split_succ,List.map_cons,List.drop_nil,ih,List.replicate_succ]
      rfl
  simp only [packets,len,if_pos (show 7 ≤ 32 * (k+1) by omega),Pack.split_succ,
    List.map_cons,List.take_of_length_le (show (TreeCodec.encode doc).length ≤ 32 by omega),
    List.drop_eq_nil_of_le (show (TreeCodec.encode doc).length ≤ 32 by omega),aux]
  rfl

private def opening (n : Nat) : Word :=
  ('~', Role.fenceOpen, packet) ::
    (List.replicate n ('~', Role.fenceOpen, default) ++ [('\n', Role.codeBlock, default)])

private def closing (m : Nat) : Word :=
  List.replicate m ('~', Role.fenceClose, default)

private theorem copies {A : Type} (m n : Nat) (x : A) :
    List.replicate (m+n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

private theorem closing_add (m k : Nat) : closing (m+k) = closing m ++ closing k :=
  copies _ _ _

private theorem spelling (n m : Nat) :
    source (opening n ++ closing m) = ticks (n+1) ++ ['\n'] ++ ticks m := by
  simp [source,opening,closing,ticks,List.map_replicate,List.replicate_succ]

private theorem roles (n m : Nat) :
    tags (opening n ++ closing m) = List.replicate (n+1) Role.fenceOpen ++
      [Role.codeBlock] ++ List.replicate m Role.fenceClose := by
  simp [tags,opening,closing,List.map_replicate,List.replicate_succ]

private theorem data (n m : Nat) :
    Sync.payload (opening n ++ closing m) = packets (source (opening n ++ closing m)).length doc := by
  rw [spelling]
  have len : (ticks (n+1) ++ ['\n'] ++ ticks m).length = (n + 1 + m) + 1 := by
    simp [ticks]; omega
  rw [len,packets_doc,copies (n+1),List.replicate_succ' (n := n)]
  simp [Sync.payload,opening,closing,List.map_replicate]

private theorem canonical_closer (n m : Nat) (hn : 2 ≤ n) (hm : 0 < m) :
    language (opening n ++ closing m) ↔ n+1 ≤ m := by
  constructor
  · intro ok
    by_cases lt : n+1 ≤ m
    · exact lt
    have own := ((decompose _).mp ok).2.1
    rw [ownership,spelling,roles,fence_roles_short _ _ (by omega) hm (by omega),
      List.append_cancel_left_eq] at own
    cases m with
    | zero => contradiction
    | succ => simp [List.replicate_succ] at own
  · intro le
    apply (canonical _).mpr
    apply tracks_injective
    · rw [source_eq]
    · rw [tags_eq,spelling,roles,fence_roles _ _ (by omega) le]
    · rw [payload_eq,data,spelling,fence_parse _ _ (by omega) le]; rfl

private theorem collision {Q : Type} (qs : List Q) (f : Nat → Q)
    (inside : ∀ i, f i ∈ qs) : ∃ i j, i < j ∧ f i = f j := by
  induction qs generalizing f with
  | nil => have := inside 0; contradiction
  | cons q qs ih =>
    apply Classical.byContradiction
    intro no
    have off : ∃ i, ∀ n, f (i+n) ≠ q := by
      by_cases seen : ∃ i, f i = q
      · obtain ⟨i,e⟩ := seen
        exact ⟨i+1,fun n h => no ⟨i,i+1+n,by omega,e.trans h.symm⟩⟩
      · exact ⟨0,fun n h => seen ⟨_,h⟩⟩
    obtain ⟨i,h⟩ := off
    obtain ⟨j,k,lt,e⟩ := ih (fun n => f (i+n)) fun n =>
      (List.mem_cons.mp (inside _)).resolve_left (h n)
    exact no ⟨i+j,i+k,by omega,e⟩

/-- In the first word the second line is too short, though it claims to
close the fence. Extending this line by one or two copies of the same
suffix yields canonical words. The first extension preserves the given
finite-state observation. -/
theorem pair_witness (p : IG.Probe Letter Bool) :
    ∃ u v : Word, twoRuns u ∧ ¬ language u ∧ p.run u = p.run (u ++ v) ∧
      (twoRuns (u ++ v) ∧ language (u ++ v)) ∧
      (twoRuns (u ++ v ++ v) ∧ language (u ++ v ++ v)) := by
  obtain ⟨Q,d,out,run⟩ := p.finite
  obtain ⟨i,j,lt,eq⟩ := collision d.states (fun k => d.run (closing (k+3))) (fun _ => d.all _)
  let u := opening (j+2) ++ closing (i+3)
  let v := closing (j-i)
  have append : u ++ v = opening (j+2) ++ closing (j+3) := by
    unfold u v
    rw [List.append_assoc,← closing_add,show i+3+(j-i) = j+3 by omega]
  refine ⟨u,v,⟨_,_,by omega,by omega,spelling (j+2) (i+3)⟩,
    mt (canonical_closer _ _ (by omega) (by omega)).mp (by omega),?_,?_,?_⟩
  · rw [append,← run,← run]
    simp only [u,IG.Look.DFA.run,List.foldr_append] at eq ⊢
    rw [eq]
  · rw [append]
    refine ⟨⟨_,_,by omega,by omega,spelling (j+2) (j+3)⟩,?_⟩
    exact (canonical_closer _ _ (by omega) (by omega)).mpr (by omega)
  · rw [append,List.append_assoc,← closing_add]
    refine ⟨⟨_,_,by omega,by omega,spelling (j+2) (j+3+(j-i))⟩,?_⟩
    exact (canonical_closer _ _ (by omega) (by omega)).mpr (by omega)

theorem witness (p : IG.Probe Letter Bool) :
    ∃ u v : Word, twoRuns u ∧ ¬ language u ∧ p.run u = p.run (u ++ v) ∧
      language (u ++ v) ∧ language (u ++ v ++ v) := by
  obtain ⟨u,v,r,bad,e,h,k⟩ := pair_witness p
  exact ⟨u,v,r,bad,e,h.2,k.2⟩

/-- One malformed annotation passes every necessary homomorphic stack
test simultaneously, as well as the chosen necessary regular test. -/
theorem counterfeit (p : IG.Probe Letter Bool) (regular : ∀ w, language w → p.run w = true) :
    ∃ w, twoRuns w ∧ ¬ language w ∧ p.run w = true ∧
      ∀ c : Track Letter, (∀ z, language z → c.accept z = true) → c.accept w = true := by
  obtain ⟨u,v,r,bad,e,h,k⟩ := witness p
  exact ⟨u,r,bad,e.trans (regular _ h),fun c t => c.shrink u v (t _ h) (t _ k)⟩

/-- Even if behavior outside the two-run domain is unrestricted, a
regular guard and a conjunction of these tracks cannot suffice. -/
theorem not_tracks_on_pairs (p : IG.Probe Letter Bool) (checks : List (Track Letter)) :
    ¬ ∀ w, twoRuns w → (language w ↔ Trace.valid p checks w = true) := by
  intro exactness
  have accepted (w : Word) (ok : twoRuns w ∧ language w) :
      p.run w = true ∧ ∀ c ∈ checks, c.accept w = true := by
    simpa only [Trace.valid,Bool.and_eq_true,List.all_eq_true] using (exactness w ok.1).mp ok.2
  obtain ⟨u,v,r,bad,e,h,k⟩ := pair_witness p
  apply bad
  apply (exactness u r).mpr
  rw [Trace.valid,Bool.and_eq_true,List.all_eq_true]
  exact ⟨e.trans (accepted _ h).1,fun c m =>
    c.shrink u v ((accepted _ h).2 c m) ((accepted _ k).2 c m)⟩

/-- This lower bound concerns only fixed per-letter action packets accepted
by empty stack, with a regular guard. It does not apply to arbitrary IGs. -/
theorem not_tracks (p : IG.Probe Letter Bool) (checks : List (Track Letter)) :
    ¬ ∀ w, language w ↔ Trace.valid p checks w = true :=
  fun h => not_tracks_on_pairs p checks fun w _ => h w

end CM.Meet.Stacks
