import CM.Surface.NonMCFL
import CM.Sync.Meet
import CM.Sync.Union

/-!
# Synchronized fence classification

On a regular family of documents an entire unbounded negative case is
context-free. Guess one offending row and pair its last n tildes with the
n opening tildes. The other rows may have arbitrary length. The positive
case uses the ordinary indexed grammar in CM.MultiIG.
-/

namespace CM.Sync.Fence
open IG Whole.Lower

def Template (xs : Chars) : Prop := ∃ n ms, xs = Multi.source n ms ∧ 3 ≤ n

theorem template_first {xs} (h : Template xs) : xs.head? = some '~' := by
  obtain ⟨n,ms,rfl,hn⟩ := h
  cases n with
  | zero => contradiction
  | succ n => simp [Multi.source,ticks,List.replicate_succ]

theorem template_ne {xs} (h : Template xs) : xs ≠ [] := by
  rintro rfl
  have := template_first h
  contradiction

def OnlyCode (xs : Chars) : Prop :=
  ∃ i s, (Surface.parse (String.mk xs)).trees = [.code i s]

theorem onlyCode_iff (n ms) (hn : 3 ≤ n) :
    OnlyCode (Multi.source n ms) ↔ ∀ m ∈ ms, m < n :=
  Surface.FenceIG.only_code_iff n ms hn

def language (w : List (Char × Bool)) : Prop :=
  ∃ xs b, Template xs ∧ (b = true ↔ OnlyCode xs) ∧ w = xs.map (fun c => (c,b))

namespace Negative

inductive Name
  | start | middle | rows | free
  deriving DecidableEq, Repr

/-- Seven ordinary context-free rules embedded as copy rules of an IG.
The middle symbol grows the opening and the offending row together. -/
def grammar : IG.Grammar Name Unit Char where
  start := .start
  rules := [
    .copy .start [.inr '~', .inr '~', .inr '~', .inl .middle, .inr '~', .inr '~', .inr '~',
                  .inr '\n', .inl .rows, .inr 'x', .inr '\n'],
    .copy .middle [.inr '~', .inl .middle, .inr '~'],
    .copy .middle [.inr '\n', .inl .rows, .inl .free],
    .copy .rows [.inl .free, .inr '\n', .inl .rows],
    .copy .rows [],
    .copy .free [.inr '~', .inl .free],
    .copy .free [] ]

def negative (xs : Chars) : Prop :=
  ∃ n ms, xs = Multi.source n ms ∧ 3 ≤ n ∧ ∃ m ∈ ms, n ≤ m

private def rows (ms : List Nat) := ms.flatMap fun m => ticks m ++ ['\n']

private def shell (n : Nat) (pre : List Nat) (m : Nat) : Chars :=
  ticks n ++ ['\n'] ++ rows pre ++ ticks m

private theorem grow (n : Nat) (pre : List Nat) (m : Nat) :
    shell (n+1) pre (m+1) = '~' :: (shell n pre m ++ ['~']) := by
  unfold shell ticks
  rw [List.replicate_succ (n := n),List.replicate_succ' (n := m)]
  simp

private theorem join (n m : Nat) (pre post : List Nat) :
    Multi.source n (pre ++ m :: post) =
      shell n pre m ++ '\n' :: (rows post ++ ['x','\n']) := by
  simp [Multi.source,rows,shell]

private def means : Name → Chars → Prop
  | .start, w => negative w
  | .middle, w => ∃ n pre m, w = shell n pre m ∧ n ≤ m
  | .rows, w => ∃ ms, w = rows ms
  | .free, w => ∃ m, w = ticks m

private def sequence : Form Name Char → Chars → Prop
  | [], w => w = []
  | .inr a :: rhs, w => ∃ v, w = a :: v ∧ sequence rhs v
  | .inl x :: rhs, w => ∃ u v, w = u ++ v ∧ means x u ∧ sequence rhs v

private theorem copy_sound {x rhs w}
    (m : IG.Rule.copy x rhs ∈ grammar.rules) (h : sequence rhs w) : means x w := by
  simp [grammar] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [sequence,means] at h
    obtain ⟨_,rfl,_,rfl,_,rfl,_,_,rfl,⟨n,pre,m,rfl,le⟩,_,rfl,_,rfl,_,rfl,_,rfl,
      _,_,rfl,⟨post,rfl⟩,_,rfl,_,rfl,rfl⟩ := h
    refine ⟨n+3,pre ++ (m+3)::post,?_,by omega,m+3,by simp,by omega⟩
    rw [join,grow,grow,grow]
    simp
  · simp only [sequence,means] at h
    obtain ⟨_,rfl,_,_,rfl,⟨n,pre,m,rfl,le⟩,_,rfl,rfl⟩ := h
    exact ⟨n+1,pre,m+1,(grow n pre m).symm,Nat.succ_le_succ le⟩
  · simp only [sequence,means] at h
    obtain ⟨_,rfl,_,_,rfl,⟨pre,rfl⟩,_,_,rfl,⟨m,rfl⟩,rfl⟩ := h
    exact ⟨0,pre,m,by simp [shell,ticks],Nat.zero_le _⟩
  · simp only [sequence,means] at h
    obtain ⟨_,_,rfl,⟨m,rfl⟩,_,rfl,_,_,rfl,⟨ms,rfl⟩,rfl⟩ := h
    exact ⟨m::ms,by simp [rows]⟩
  · exact ⟨[],h⟩
  · simp only [sequence,means] at h
    obtain ⟨_,rfl,_,_,rfl,⟨m,rfl⟩,rfl⟩ := h
    exact ⟨m+1,by simp [ticks,List.replicate_succ]⟩
  · exact ⟨0,h⟩

theorem sound {w} (d : grammar.Generates w) : negative w := by
  refine IG.Grammar.Derives.rec
    (motive_1 := fun x _ w _ => means x w)
    (motive_2 := fun _ rhs w _ => sequence rhs w)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro _ _ _ _ m _ ih; exact copy_sound m ih
  · intro _ _ _ _ _ m; simp [grammar] at m
  · intro _ _ _ _ _ m; simp [grammar] at m
  · intro; rfl
  · intro _ _ _ _ _ ih; exact ⟨_,rfl,ih⟩
  · intro _ _ _ _ _ _ _ l r; exact ⟨_,_,rfl,l,r⟩

private theorem free_ok (m : Nat) : grammar.Derives .free [] (ticks m) := by
  induction m with
  | zero => exact .copy (rhs := []) (by simp [grammar]) .nil
  | succ m ih =>
    rw [ticks,List.replicate_succ,← List.append_nil (List.replicate m '~')]
    exact .copy (rhs := [.inr '~',.inl .free]) (by simp [grammar]) (.terminal (.child ih .nil))

private theorem rows_ok (ms : List Nat) : grammar.Derives .rows [] (rows ms) := by
  induction ms with
  | nil => exact .copy (rhs := []) (by simp [grammar]) .nil
  | cons m ms ih =>
    have e : rows (m::ms) = ticks m ++ '\n' :: (rows ms ++ []) := by simp [rows]
    rw [e]
    exact .copy (rhs := [.inl .free,.inr '\n',.inl .rows]) (by simp [grammar])
      (.child (free_ok m) (.terminal (.child ih .nil)))

private theorem shell_ok (n m : Nat) (pre : List Nat) (le : n ≤ m) :
    grammar.Derives .middle [] (shell n pre m) := by
  induction n generalizing m with
  | zero =>
    have e : shell 0 pre m = '\n' :: (rows pre ++ (ticks m ++ [])) := by simp [shell,ticks]
    rw [e]
    exact .copy (rhs := [.inr '\n', .inl .rows, .inl .free]) (by simp [grammar])
      (.terminal (.child (rows_ok pre) (.child (free_ok m) .nil)))
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [grow]
      exact .copy (rhs := [.inr '~', .inl .middle, .inr '~']) (by simp [grammar])
        (.terminal (.child (ih m (by omega)) (.terminal .nil)))

theorem complete {w} (h : negative w) : grammar.Generates w := by
  obtain ⟨n,ms,rfl,hn,m,mem,le⟩ := h
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp mem
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
  subst m
  rw [Nat.add_comm 3 i,Nat.add_comm 3 j] at *
  have eq : Multi.source (i+3) (pre ++ (j+3)::post) =
      '~' :: '~' :: '~' :: (shell i pre j ++
      '~' :: '~' :: '~' :: '\n' :: (rows post ++ ['x','\n'])) := by
    rw [join,grow,grow,grow]
    simp
  rw [eq]
  exact .copy (rhs := [.inr '~', .inr '~', .inr '~', .inl .middle, .inr '~', .inr '~', .inr '~',
                      .inr '\n', .inl .rows, .inr 'x', .inr '\n']) (by simp [grammar])
    (.terminal (.terminal (.terminal (.child (shell_ok i j pre (by omega))
      (.terminal (.terminal (.terminal (.terminal
        (.child (rows_ok post) (.terminal (.terminal .nil)))))))))))

theorem generates_iff (w : Chars) : grammar.Generates w ↔ negative w :=
  ⟨sound,complete⟩

end Negative

theorem positive_iff (xs : Chars) : Multi.Raw xs ↔ Template xs ∧ OnlyCode xs := by
  constructor
  · rintro ⟨n,ms,rfl,hn,h⟩
    exact ⟨⟨n,ms,rfl,hn⟩,(onlyCode_iff n ms hn).mpr h⟩
  · rintro ⟨⟨n,ms,rfl,hn⟩,h⟩
    exact ⟨n,ms,rfl,hn,(onlyCode_iff n ms hn).mp h⟩

theorem negative_iff (xs : Chars) :
    Negative.negative xs ↔ Template xs ∧ ¬ OnlyCode xs := by
  constructor
  · rintro ⟨n,ms,rfl,hn,m,hm,le⟩
    exact ⟨⟨n,ms,rfl,hn⟩,fun h => Nat.not_lt.mpr le ((onlyCode_iff n ms hn).mp h m hm)⟩
  · rintro ⟨⟨n,ms,rfl,hn⟩,h⟩
    refine ⟨n,ms,rfl,hn,?_⟩
    apply Classical.byContradiction
    intro no
    exact h ((onlyCode_iff n ms hn).mpr fun m hm =>
      Nat.lt_of_not_ge (fun le => no ⟨m,hm,le⟩))

def grammar := IG.Union.grammar
  (IG.Hom.compile MultiIG.raw (fun a => [(a,true)]))
  (IG.Hom.compile Negative.grammar (fun a => [(a,false)]))

theorem generates_iff (w : List (Char × Bool)) : grammar.Generates w ↔ language w := by
  simp only [grammar,IG.Union.generates_iff,IG.Hom.compile_iff,MultiIG.raw_iff,
    Negative.generates_iff,positive_iff,negative_iff,← List.map_eq_flatMap]
  constructor
  · rintro (⟨xs,⟨ht,h⟩,rfl⟩|⟨xs,⟨ht,h⟩,rfl⟩)
    · exact ⟨xs,true,ht,iff_of_true rfl h,rfl⟩
    · exact ⟨xs,false,ht,iff_of_false (by decide) h,rfl⟩
  · rintro ⟨xs,b,ht,h,rfl⟩
    cases b
    · exact .inr ⟨_,⟨ht,fun e => by cases h.mpr e⟩,rfl⟩
    · exact .inl ⟨_,⟨ht,h.mp rfl⟩,rfl⟩

theorem indexed : IG.Indexed language := ⟨_,_,grammar,generates_iff⟩
theorem finiteMeet : IG.FiniteMeet language := indexed.finiteMeet

theorem erase (xs : Chars) (b : Bool) :
    (xs.map (fun c => (c,b))).map Prod.fst = xs := by simp [Function.comp_def]

theorem map_iff (xs : Chars) (b : Bool) :
    language (xs.map (fun c => (c,b))) ↔ Template xs ∧ (b = true ↔ OnlyCode xs) := by
  constructor
  · rintro ⟨ys,flag,ht,h,e⟩
    have eq : xs = ys := by simpa only [erase] using congrArg (List.map Prod.fst) e
    subst ys
    obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil (template_ne ht)
    have eq : b = flag := (Prod.mk.inj (List.cons.inj e).1).2
    subst flag
    exact ⟨ht,h⟩
  · rintro ⟨ht,h⟩; exact ⟨xs,b,ht,h,rfl⟩

/-- Both positive and negative parses are covered with no promise on the widths. -/
theorem template_iff (n ms) (hn : 3 ≤ n) (b : Bool) :
    grammar.Generates ((Multi.source n ms).map (fun c => (c,b))) ↔
      (b = true ↔ ∀ m ∈ ms, m < n) := by
  rw [generates_iff,map_iff,onlyCode_iff n ms hn,and_iff_right ⟨n,ms,rfl,hn⟩]

private def read : Observer (Char × Bool) Bool :=
  ⟨[false,true],by intro b; cases b <;> simp, true,fun s a => s && a.2, fun s => s = true⟩

private theorem fold (xs : Chars) (b s : Bool) :
    (xs.map (fun c => (c,b))).foldl read.step s = (s && (xs.isEmpty || b)) := by
  induction xs generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    cases b <;> cases s <;> simp [read]

private theorem project (xs : Chars) (b : Bool) :
    (xs.map (fun c => (c,b))).filterMap (fun t => some t.1) = xs := by
  induction xs <;> simp_all

theorem not_mcfl : ¬ MCFL language := by
  apply read.not_mcfl (fun t => some t.1)
  intro n ms hn
  constructor
  · rintro ⟨_,⟨xs,b,ht,h,rfl⟩,ok,e⟩
    rw [project] at e
    subst xs
    change ((Multi.source n ms).map (fun c => (c,b))).foldl read.step true = true at ok
    rw [fold,List.isEmpty_eq_false_iff.mpr (template_ne ht)] at ok
    exact (onlyCode_iff n ms hn).mp (h.mp (by simpa using ok))
  · intro short
    have ht : Template (Multi.source n ms) := ⟨n,ms,rfl,hn⟩
    refine ⟨_,⟨_,true,ht,iff_of_true rfl ((onlyCode_iff n ms hn).mpr short),rfl⟩,?_,project _ _⟩
    change ((Multi.source n ms).map (fun c => (c,true))).foldl read.step true = true
    simp [fold]

theorem separation : IG.FiniteMeet language ∧ ¬ MCFL language := ⟨finiteMeet,not_mcfl⟩

end CM.Sync.Fence
