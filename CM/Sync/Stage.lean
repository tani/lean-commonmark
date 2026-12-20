import CM.Sync.Flag
import CM.Sync.Fence
import CM.Sync.Templates
import CM.Sync.Trace

/-!
# One synchronous syntax observation on every input

On the two disjoint regular source families we observe a parser result.
Every other source receives false, including the empty input (no letters).
The same bit is repeated on each scalar. This is a coarse observation,
independent of any encoding of the rest of the syntax tree.
-/
namespace CM.Sync.Stage
open IG Surface.Machine Whole.Lower

def code : List Surface.Tree → Bool
  | [.code _ _] => true
  | _ => false

theorem code_iff (xs : Chars) :
    code (Surface.parse (String.mk xs)).trees = true ↔ Fence.OnlyCode xs := by
  unfold Fence.OnlyCode
  generalize (Surface.parse (String.mk xs)).trees = ts
  cases ts with
  | nil => simp [code]
  | cons t ts => cases ts <;> cases t <;> simp [code]

def status (xs : Chars) : Bool :=
  if Templates.isProgram.run xs then plain (CM.parse (String.mk xs))
  else if Templates.isFence.run xs then code (Surface.parse (String.mk xs)).trees
  else false

def mark (xs : Chars) : List (Char × Bool) :=
  let b := status xs
  xs.map (fun c => (c,b))

def language (w : List (Char × Bool)) : Prop := ∃ xs, w = mark xs

theorem erase (xs : Chars) : (mark xs).map Prod.fst = xs := Fence.erase _ _

theorem length (xs : Chars) : (mark xs).length = xs.length := List.length_map _

theorem canonical (w : List (Char × Bool)) :
    language w ↔ w = mark (w.map Prod.fst) := by
  constructor
  · rintro ⟨xs,rfl⟩; rw [erase]
  · exact fun h => ⟨_,h⟩

theorem status_program (ops : List Op) : status (program ops) = true ↔ Valid ops := by
  have yes := (Templates.program_iff _).mpr ⟨ops,rfl⟩
  rw [status,if_pos yes,plain_iff]

theorem status_code {xs : Chars} (h : Fence.Template xs) :
    status xs = true ↔ Fence.OnlyCode xs := by
  have no : Templates.isProgram.run xs ≠ true := by
    intro yes
    obtain ⟨ops,rfl⟩ := (Templates.program_iff _).mp yes
    have bad := Fence.template_first h
    change some '\\' = some '~' at bad
    contradiction
  rw [status,if_neg no,if_pos ((Templates.fence_iff _).mpr h),code_iff]

theorem status_fence (n ms) (hn : 3 ≤ n) :
    status (Multi.source n ms) = true ↔ ∀ m ∈ ms, m < n :=
  (status_code ⟨n,ms,rfl,hn⟩).trans (Fence.onlyCode_iff n ms hn)

theorem status_outside {xs : Chars} (hp : Templates.isProgram.run xs = false)
    (hf : Templates.isFence.run xs = false) : status xs = false := by
  simp [status,hp,hf]

/-- The complement is taken only on the two regular source tests. -/
def outside : Probe Char Bool := (Templates.isProgram.disj Templates.isFence).neg

theorem outside_iff (xs : Chars) : outside.run xs = true ↔
    Templates.isProgram.run xs = false ∧ Templates.isFence.run xs = false := by
  change (!(Templates.isProgram.run xs || Templates.isFence.run xs)) = true ↔ _
  simp

def remainder (w : List (Char × Bool)) : Prop :=
  ∃ xs, outside.run xs = true ∧ xs.map (fun c => (c,false)) = w

theorem remainder_indexed : Indexed remainder := by
  let d : PEG.Finite.Domain Char := ⟨IG.Classes.chars,IG.Classes.mem_chars⟩
  have all : Indexed (fun _ : Chars => True) := by
    have e (xs : Chars) : xs.flatMap (fun _ => ([] : List Surface.Edge)) = [] := by
      induction xs <;> simp_all
    simpa [e,CIG.Tracks.matchTree] using Trace.tree_indexed d (fun _ => [])
  simpa only [remainder,← List.map_eq_flatMap,true_and] using
    (all.filter outside).emit (fun c => [(c,false)])

theorem branches (w : List (Char × Bool)) :
    language w ↔ Paragraph.graph w ∨ Fence.language w ∨ remainder w := by
  constructor
  · rintro ⟨xs,rfl⟩
    cases hp : Templates.isProgram.run xs with
    | true =>
      obtain ⟨ops,rfl⟩ := (Templates.program_iff _).mp hp
      exact .inl ⟨ops,_,status_program ops,rfl⟩
    | false =>
      cases hf : Templates.isFence.run xs with
      | true =>
        have h := (Templates.fence_iff _).mp hf
        exact .inr (.inl ⟨xs,_,h,status_code h,rfl⟩)
      | false =>
        refine .inr (.inr ⟨xs,(outside_iff _).mpr ⟨hp,hf⟩,?_⟩)
        simp [mark,status_outside hp hf]
  · have same {a b : Bool} {p : Prop} (h : a = true ↔ p) (t : b = true ↔ p) : a = b := by
      exact Bool.eq_iff_iff.mpr (h.trans t.symm)
    rintro (⟨ops,b,h,rfl⟩|⟨xs,b,ht,h,rfl⟩|⟨xs,ho,rfl⟩)
    · exact ⟨program ops,by rw [same h (status_program ops)]; rfl⟩
    · exact ⟨xs,by rw [same h (status_code ht)]; rfl⟩
    · obtain ⟨hp,hf⟩ := (outside_iff _).mp ho
      exact ⟨xs,by simp [mark,status_outside hp hf]⟩

/-- Each ordinary indexed language includes the complete fence branch
and the regular remainder. They differ only in the paragraph test. -/
def factor (g : Paragraph.G) (w : List (Char × Bool)) : Prop :=
  (Paragraph.factor g).Generates w ∨ Fence.language w ∨ remainder w

theorem factor_indexed (g : Paragraph.G) : Indexed (factor g) :=
  (Indexed.base _).union (Fence.indexed.union remainder_indexed)

theorem two (w : List (Char × Bool)) :
    language w ↔ factor Paragraph.emphasis w ∧ factor Paragraph.brackets w := by
  rw [branches,Paragraph.graph_iff,and_or_right]
  rfl

theorem finiteMeet : FiniteMeet language :=
  FiniteMeet.two (factor_indexed _) (factor_indexed _) two

/-- The last bit suffices on every nonempty synchronized source.
The initial state treats the empty source as negative. -/
def observer : Observer (Char × Bool) Bool where
  states := [false,true]
  all := by intro b; cases b <;> simp
  start := false
  step _ a := a.2
  accept b := b = true

private theorem project (xs : Chars) (b : Bool) :
    (xs.map (fun c => (c,b))).filterMap (fun a => some a.1) = xs := by
  induction xs <;> simp_all

theorem observe (xs : Chars) : observer.run (mark xs) = status xs := by
  have aux (ys : Chars) (b : Bool) :
      (ys.map (fun c => (c,b))).foldl observer.step b = b := by
    induction ys <;> simp_all [observer]
  cases xs with
  | nil => rfl
  | cons x xs => exact aux xs _

theorem slice (xs : Chars) :
    observer.slice (fun a => some a.1) language xs ↔ status xs = true := by
  constructor
  · rintro ⟨_,⟨ys,rfl⟩,ok,e⟩
    unfold mark at e
    rw [project] at e
    subst ys
    exact (observe _).symm.trans ok
  · intro h
    exact ⟨_,⟨xs,rfl⟩,(observe _).trans h,project xs _⟩

theorem not_indexed : ¬ Indexed language :=
  annotation_not_indexed _ _ observer (fun ops => (slice _).trans (status_program ops))

theorem not_mcfl : ¬ MCFL language :=
  observer.not_mcfl _ _ (fun n ms hn => (slice _).trans (status_fence n ms hn))

theorem separation : FiniteMeet language ∧ ¬ Indexed language ∧ ¬ MCFL language :=
  ⟨finiteMeet,not_indexed,not_mcfl⟩

end CM.Sync.Stage
