import CM.Whole.SharedSlice
import CM.Whole.Pool
import CM.Whole.References

/-! Decoding and lower bounds for the shared representation. -/
namespace CM.Whole.Sharing

theorem dictionary_eq (xs : Chars) :
    dictionary xs = References.collect {} (References.extract (normalize (String.mk xs))).2 := by
  rw [dictionary,References.blocks_eq]

def read (w : Word) : Option (Chars × Document) := do
  let (xs,d) ← decode w
  let result := forest (unpack (dictionary xs)) d
  guard (decide (write xs result = w))
  return (xs,result)

theorem read_write (xs : Chars) (d : Document) :
    read (write xs d) = some (xs,d) := by
  simp [read,write,decode_encode,forest_cancel,guard]

theorem read_iff (w : Word) (xs : Chars) (d : Document) :
    read w = some (xs,d) ↔ w = write xs d := by
  refine ⟨?_,fun e => e.symm ▸ read_write xs d⟩
  unfold read
  simp only [Option.bind_eq_bind,Option.bind_eq_some,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  rintro ⟨u,z,_,_,ok,rfl,rfl⟩
  apply Classical.byContradiction; intro hne
  simp [guard,Ne.symm hne] at ok

def language : Word → Prop := Lower.Graph write

theorem encoded_iff (xs : Chars) (d : Document) :
    language (write xs d) ↔ Parses (String.mk xs) d := by
  rw [parses_iff]
  constructor
  · rintro ⟨ys,h⟩
    have e := congrArg read h
    rw [read_write,read_write,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,h⟩ := e
    exact h.symm
  · intro h; exact ⟨xs,by rw [h]⟩

theorem observes (xs : Chars) (d : Document) :
    Fence.observe.accept (Fence.observe.run (write xs d)) ↔ Multi.seesX d := by
  rw [write,Fence.exact_query]
  cases d with
  | nil => rfl
  | cons t ts => cases t <;> rfl

theorem not_mcfl : ¬ Lower.MCFL language :=
  Lower.graph_not_mcfl write Fence.observe sourceLetter (fun xs _ => project xs _) observes

theorem not_conventional : ¬ Lower.Conventional language := fun h => not_mcfl h.mcfl

private theorem pack_one (w : Chars) (h : DyckTree w) :
    pack (dictionary (candidate w)) (target w) = SharedSlice.pointer := by
  let r := dictionary (candidate w)
  have env_eq : r = ({} : Refs).insertIfNew "x" (target w) := by
    have b := Triplicate.bindings w h.parens h.dyck
    exact b
  have found : same r (target w) "x" = true := by
    rw [same_iff,env_eq]; simp [Std.HashMap.getElem?_insertIfNew]
  have good : (r.keys.find? (same r (target w))).isSome = true :=
    List.find?_isSome.mpr ⟨"x",by simp [Std.HashMap.mem_keys,env_eq],found⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp good
  have key : k = "x" := by
    have mem := List.mem_of_find?_eq_some hk
    rw [Std.HashMap.mem_keys,env_eq,Std.HashMap.mem_insertIfNew] at mem
    exact (eq_of_beq (mem.resolve_right (by simp))).symm
  subst k
  unfold pack
  rw [hk]; rfl

theorem write_doc (w : Chars) (h : DyckTree w) :
    write (candidate w) (Triplicate.doc w) = SharedSlice.packed w := by
  simp only [write,Triplicate.doc,forest,branch,nodes,node,pack_one w h]
  rfl

private theorem gate_eq (xs : Chars) (d : Document) :
    gate.run (write xs d) = true ↔ gate.run (encode xs d) = true := by
  rw [write,gate_iff,gate_iff]
  apply and_congr_right
  intro _
  cases d with
  | nil => simp [forest]
  | cons t ts =>
    cases t <;> cases ts <;> simp [forest,branch]

/-- Exactly the same regular filter on the full shared graph gives
the copy-only grammar exhibited in SharedSlice. -/
theorem slice_iff (t : Word) :
    (language t ∧ gate.run t = true) ↔ SharedSlice.grammar.Generates t := by
  rw [SharedSlice.generates_iff,SharedSlice.shared_iff]
  constructor
  · rintro ⟨⟨xs,rfl⟩,ok⟩
    obtain ⟨w,h,rfl⟩ := (visible.filter_iff xs).mp ((gate_eq xs _).mp ok)
    refine ⟨w,h,?_⟩
    change write _ (CM.parse (Triplicate.source w)) = _
    rw [Triplicate.parse_yes w h.parens h.dyck,write_doc w h]
  · rintro ⟨w,h,rfl⟩
    rw [← write_doc w h]
    constructor
    · exact (encoded_iff ..).mpr ((parses_iff ..).mpr (Triplicate.parse_yes w h.parens h.dyck))
    · rw [gate_eq,gate_iff]
      exact ⟨⟨w,h.parens,rfl⟩,_,rfl⟩

end CM.Whole.Sharing
