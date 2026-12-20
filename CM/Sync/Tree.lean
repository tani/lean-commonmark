import CM.Sync.TreeBase

/-! A letter projection yields the structural annotation without decoding
any number, string, definition or recursive field. -/
namespace CM.Sync.TreeCodec
open Symbol

def event : Symbol → Option Surface.Edge
  | .edge e => some e
  | _ => none

private theorem skip_string (s : String) : (string s).filterMap event = [] := by
  simp [string,List.filterMap_map,Function.comp_def,event]

private theorem skip_number (n : Nat) : (number n).filterMap event = [] := by
  cases n with
  | zero => simp [number,event]
  | succ n =>
    rw [number]
    split <;> simp [event,skip_number (n/2)]
termination_by n
decreasing_by all_goals omega

private theorem skip_initial (n : Option Nat) : (initial n).filterMap event = [] := by
  cases n <;> simp [initial,event,skip_number]

private theorem skip_target (t : Target) : (targetFields t).filterMap event = [] := by
  simp [targetFields,skip_string]

private theorem skip_destination (d : Surface.Destination) :
    (destination d).filterMap event = [] := by
  cases d <;> simp [destination,event,skip_string,skip_target]

private theorem skip_definitions (ds : Whole.References.Tape) (w : Tape) :
    (definitions ds w).filterMap event = w.filterMap event := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d; simp [definitions,event,skip_target,ih]

mutual
  theorem leaf_events (x : Surface.Inline) (w : Tape) :
      (edge (true,spanKind x) :: leaf x (edge (false,spanKind x) :: w)).filterMap event =
        Surface.leaf x ++ w.filterMap event := by
    cases x with
    | emph xs | strong xs | link _ xs | image _ xs =>
      simp [spanKind,leaf,event,Surface.leaf,Surface.surround,skip_destination,spans_events xs]
    | _ => simp [spanKind,leaf,event,Surface.leaf,Surface.surround,skip_string]
  termination_by sizeOf x

  theorem spans_events (xs : List Surface.Inline) (w : Tape) :
      (spans xs w).filterMap event = Surface.leaves xs ++ w.filterMap event := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [spans,leaf_events x,spans_events xs,Surface.leaves,List.append_assoc]
  termination_by sizeOf xs
end

mutual
  theorem block_events (x : Surface.Tree) (w : Tape) :
      (edge (true,blockKind x) :: block x (edge (false,blockKind x) :: w)).filterMap event =
        Surface.branch x ++ w.filterMap event := by
    cases x with
    | quote ts =>
      simp [blockKind,block,event,Surface.branch,Surface.surround,blocks_events ts]
    | list n t xs =>
      cases t <;> simp [blockKind,block,event,Surface.branch,Surface.surround,
        skip_initial,items_events xs]
    | _ => simp [blockKind,block,event,Surface.branch,Surface.surround,skip_string,skip_number,
        spans_events]
  termination_by sizeOf x

  theorem blocks_events (xs : Forest) (w : Tape) :
      (blocks xs w).filterMap event = Surface.outline xs ++ w.filterMap event := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [blocks,block_events x,blocks_events xs,Surface.outline,List.append_assoc]
  termination_by sizeOf xs

  theorem items_events (xs : List Forest) (w : Tape) :
      (items xs w).filterMap event = Surface.items xs ++ w.filterMap event := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp [items,Surface.items,Surface.surround,event,blocks_events x,items_events xs]
  termination_by sizeOf xs
end

theorem events_encode (d : Surface.Document) :
    (encode d).filterMap event = Surface.outline d.trees := by
  obtain ⟨ds,ts⟩ := d
  cases ds <;> cases ts
  · rfl
  all_goals rw [encode,skip_definitions,blocks_events,List.filterMap_nil,List.append_nil]

end CM.Sync.TreeCodec
