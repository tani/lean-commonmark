import CM.Sync.Document
import CM.Ext.Probe

/-!
# Reading reference presence from the synchronized tape

In reverse order the document tag resets the table. Only binding symbols
to its left can contribute. A hash set implements the finite observer, so
neither the normalized-key domain nor the set of tables is enumerated.
-/
namespace CM.Sync.Choices
open TreeCodec Whole.Deferred

private abbrev Keys := Std.HashSet String

private def view (s : Keys) : Presence :=
  fun k => if s.contains k.val then some () else none

private def collect : Symbol → Keys → Keys
  | .tag .doc, _ => {}
  | .binding k, s => s.insert k.val
  | _, s => s

private def update : Symbol → Presence → Presence
  | .tag .doc, _ => view {}
  | .binding k, s => fun j => if k.val == j.val then some () else s j
  | _, s => s

private theorem view_collect (a : Symbol) (s : Keys) :
    update a (view s) = view (collect a s) := by
  cases a with
  | binding k =>
    funext j
    simp only [update,view,collect,Std.HashSet.contains_insert]
    cases k.val == j.val <;> rfl
  | tag t => cases t <;> rfl
  | _ => rfl

private theorem view_fold (ts : Tape) (s : Keys) :
    ts.foldr update (view s) = view (ts.foldr collect s) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => rw [List.foldr_cons,ih,view_collect]; rfl

/-- The probe uses no source characters, roles, or decoded trees. -/
def table : IG.Probe Letter Presence :=
  ⟨fun w => view (w.foldr (fun a s => a.2.2.2.data.foldr collect s) {}),by
    let m : IG.Look.DFA Presence Letter :=
      ⟨ExtRefs.stores [()],ExtRefs.mem_stores _ (by simp),
       fun a s => a.2.2.2.data.foldr update s,view {}⟩
    refine ⟨_,m,id,fun w => ?_⟩
    induction w with
    | nil => rfl
    | cons a w ih =>
      change m.run w = _ at ih
      rw [IG.Look.DFA.run_cons,ih]
      exact view_fold _ _⟩

private theorem table_stream (w : Word) :
    table.run w = view (((payload w).flatMap fun p => p.2.data).foldr collect {}) := by
  have eq : w.foldr (fun a s => a.2.2.2.data.foldr collect s) ({} : Keys) =
      ((payload w).flatMap fun p => p.2.data).foldr collect {} := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.foldr_cons,ih]
      simp only [payload,List.map_cons,List.flatMap_cons,List.foldr_append]
  exact congrArg view eq

private theorem string_fold (x : String) (s : Keys) : (string x).foldr collect s = s := by
  rw [string,List.foldr_append,List.foldr_map]
  induction x.toList with
  | nil => rfl
  | cons c cs ih => exact ih

private theorem target_fold (t : Target) (s : Keys) : (targetFields t).foldr collect s = s := by
  rw [targetFields,List.foldr_append,string_fold,string_fold]

/-- Reversing insertion order preserves presence, including duplicate keys. -/
private theorem definitions_fold (ds : Whole.References.Tape) (ts : Tape)
    (s : Keys) (j : String) :
    (Surface.keySet s ds).contains j =
      (s.contains j || ((definitions ds ts).foldr collect {}).contains j) := by
  induction ds generalizing s with
  | nil => simp [Surface.keySet,definitions,collect]
  | cons x ds ih =>
    obtain ⟨k,t⟩ := x
    change (Surface.keySet (s.insert k.val) ds).contains j = _
    rw [ih,definitions,List.foldr_cons,List.foldr_append,target_fold]
    simp only [collect,Std.HashSet.contains_insert,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

private theorem table_encode (d : Surface.Document) :
    view ((encode d).foldr collect {}) = Surface.presence d.definitions := by
  obtain ⟨ds,ts⟩ := d
  have eq : view ((definitions ds (TreeCodec.blocks ts [])).foldr collect {}) = Surface.presence ds := by
    funext k
    simp [Surface.presence,view,definitions_fold ds (TreeCodec.blocks ts [])]
  cases ds <;> cases ts
  · rfl
  all_goals exact eq

theorem table_direct {w : Word} {d : Surface.Document} (h : direct w = some d) :
    table.run w = Surface.presence d.definitions := by
  unfold direct decodePackets at h
  split at h
  · contradiction
  · rw [table_stream,(decode_iff _ _).mp h,table_encode]

end CM.Sync.Choices
