import CM.Sync.Tree
import CM.Surface.Safe
import CM.Surface.Interpret

/-!
# Space bound for link-free syntax

The weight accounts for payloads, open and close edges, field terminators,
and the syntax tags. Each unmatched delimiter reserves space for a literal
and two cells per unused marker. Thus consuming two markers can pay for
the four cells that surround emphasis, even for a partial match.
-/
namespace CM.Sync.TreeCodec.Weight
open InlineGrammar Surface.Machine

mutual
  def node : CM.Inline → Nat
    | .text s | .code s | .raw s => s.toList.length + 4
    | .softBreak | .hardBreak => 3
    | .emph xs | .strong xs => sequence xs + 4
    | .link .. | .image .. => 0

  def sequence : List CM.Inline → Nat
    | [] => 0
    | x :: xs => node x + sequence xs
end

def item : Item → Nat
  | .node v => node v
  | .run d => 2 * d.left + 4

def stack (s : Stack) := (s.map item).sum

@[simp] theorem empty : stack [] = 0 := rfl
@[simp] theorem cons (x : Item) (s : Stack) : stack (x::s) = item x + stack s := by
  simp [stack]

theorem literalize (x : Item) : node (yieldNode x) ≤ item x := by
  cases x with
  | node v => exact Nat.le_refl _
  | run d =>
    simp only [yieldNode,node,item,show ∀ cs : List Char, (String.mk cs).toList = cs from
      fun _ => rfl,List.length_replicate]
    omega

private theorem seek (d : Delim) (s : Stack) (input : List CM.Inline)
    {op : Delim} {body : List CM.Inline} {rest : Stack}
    (h : nearest d input s = some (op,body,rest)) :
    item (.run op) + sequence body + stack rest ≤ stack s + sequence input := by
  induction s generalizing input with
  | nil => contradiction
  | cons x s ih =>
    rw [cons]
    cases x with
    | node v =>
      have ok := ih (v::input) h
      simp only [sequence,item] at *
      omega
    | run a =>
      rw [nearest] at h
      split at h
      · cases h
        omega
      · have ok := ih _ h
        rw [sequence] at ok
        have := literalize (.run a)
        omega

theorem close (s : Stack) (d : Delim) :
    stack (closeRun s d) ≤ stack s + item (.run d) := by
  rw [closeRun]
  split
  · simp [Nat.add_comm]
  · rename_i op body rest hit
    have paid := seek d s [] hit
    simp only [sequence,item] at paid
    split
    · simp [Nat.add_comm]
    · rename_i b _
      cases b <;> simp only [↓reduceIte,Bool.false_eq_true] <;> split
      all_goals try apply Nat.le_trans (close _ _)
      all_goals simp only [cons,item,node] <;> split <;> (try simp only [cons,item]) <;> omega
termination_by d.left
decreasing_by all_goals omega

private theorem push (s : Stack) (x : Item) :
    stack (reduceItem s x) ≤ stack s + item x := by
  cases x with
  | node v => simp [reduceItem,Nat.add_comm]
  | run d =>
    rw [reduceItem]
    split
    · exact close _ _
    · simp [Nat.add_comm]

private theorem reduce (s xs : Stack) :
    stack (xs.foldl reduceItem s) ≤ stack s + stack xs := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,cons]
    have := push s x
    have := ih (reduceItem s x)
    omega

private theorem finish (s : Stack) (xs : List CM.Inline) :
    sequence (s.foldl (fun out t => yieldNode t :: out) xs) ≤ stack s + sequence xs := by
  induction s generalizing xs with
  | nil => simp
  | cons x s ih =>
    rw [List.foldl_cons,cons]
    have next := ih (yieldNode x :: xs)
    rw [sequence] at next
    have := literalize x
    omega

theorem resolve_le (s : Stack) : sequence (resolve s) ≤ stack s := by
  unfold resolve
  apply Nat.le_trans (finish _ _)
  have bound := reduce [] s.reverse
  have snoc (a : List Nat) (n : Nat) : (a ++ [n]).sum = a.sum + n := by
    induction a with
    | nil => simp
    | cons k a ih => simp [ih,Nat.add_assoc]
  have rev : ∀ a : List Nat, a.reverse.sum = a.sum := by
    intro a
    induction a with
    | nil => rfl
    | cons n a ih => simp [snoc,ih,Nat.add_comm]
  have rev : stack s.reverse = stack s := by simp [stack,rev]
  simpa only [empty,sequence,Nat.add_zero,Nat.zero_add,rev] using bound

mutual
  theorem leaf_length (env : Refs) (x : Surface.Inline) (w : Tape)
      (h : safe (Surface.evalInline env x) = true) :
      (leaf x w).length + 2 = node (Surface.evalInline env x) + w.length := by
    cases x <;> simp only [Surface.evalInline,safe] at h
    · simp [leaf,string,node,Surface.evalInline]; omega
    · simp [leaf,string,node,Surface.evalInline]; omega
    · simp [leaf,string,node,Surface.evalInline]; omega
    · simp [leaf,node,Surface.evalInline]; omega
    · simp [leaf,node,Surface.evalInline]; omega
    · simp [leaf,node,Surface.evalInline,spans_length _ _ w h]; omega
    · simp [leaf,node,Surface.evalInline,spans_length _ _ w h]; omega
    · contradiction
    · contradiction

  theorem spans_length (env : Refs) (xs : List Surface.Inline) (w : Tape)
      (h : safeList (xs.map (Surface.evalInline env)) = true) :
      (spans xs w).length = sequence (xs.map (Surface.evalInline env)) + w.length + 1 := by
    cases xs with
    | nil => simp [spans,sequence]
    | cons x xs =>
      simp only [List.map_cons,safeList,Bool.and_eq_true] at h
      have ih := spans_length env xs w h.2
      have e := leaf_length env x (.edge (false,spanKind x) :: spans xs w) h.1
      simp only [spans,List.map_cons,sequence,List.length_cons] at e ⊢
      omega
end

open Whole.References

private theorem no_definitions (w : Whole.References.Tape) (h : collect {} w = {}) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons b w =>
    have key (xs : Whole.References.Tape) (r : Refs) (yes : r.contains b.1.val) :
        (collect r xs).contains b.1.val := by
      induction xs generalizing r with
      | nil => exact yes
      | cons a xs ih =>
        apply ih (r.insertIfNew a.1.val a.2)
        simp [Std.HashMap.contains_insertIfNew,yes]
    have hit : (collect {} (b :: w)).contains b.1.val :=
      key w (({} : Refs).insertIfNew b.1.val b.2) (by simp)
    rw [h] at hit
    simp at hit

/-- A single paragraph with no link, image or stray singleton marker. -/
theorem paragraph (s : String)
    (one : CM.blocks (normalize s) = ([.para s],{}))
    (safe : safeList (CM.inlines {} s) = true) :
    (encode (Surface.parse s)).length = sequence (CM.inlines {} s) + 6 := by
  rw [Whole.References.blocks_eq,Prod.mk.injEq] at one
  have eq : Whole.References.extract (normalize s) = ([.para s],[]) :=
    Prod.ext one.1 (no_definitions _ one.2)
  let xs := Surface.inlines (Surface.presence []) s
  have d : Surface.parse s = ⟨[],[.para xs]⟩ := by
    simp [Surface.parse,eq,Surface.build,Surface.tree,xs]
  have q := Surface.interpret_parse s
  rw [d,CM.parse,Whole.References.blocks_eq,eq] at q
  simp only [Surface.interpret,Surface.evalTree,resolveBlock,List.map_cons,List.map_nil,
    List.cons.injEq,CM.Tree.para.injEq,and_true] at q
  change xs.map (Surface.evalInline {}) = CM.inlines {} s at q
  rw [d,← q]
  rw [← q] at safe
  simp [encode,definitions,blocks,block,spans_length _ _ _ safe]

end CM.Sync.TreeCodec.Weight
