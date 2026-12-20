import CM.Sync

/-!
# Independence of the two obligations

The unrestricted tree test is already outside both IL and MCFL. Its input
may even have misplaced packet boundaries and arbitrary roles. On the
other hand, the two tests are logically independent even after imposing
the three structural factors, for the same fixed raw source.
-/
namespace CM.Sync.Choices
open Whole.Lower TreeCodec

theorem live_iff (w : Word) :
    (w.map project).all live = !(payload w).any Prod.fst := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((!a.2.2.1) && (w.map project).all live) = !(a.2.2.1 || (payload w).any Prod.fst)
    rw [ih,Bool.not_or]

theorem edges_eq (w : Word) :
    (w.map project).flatMap edges = (Layout.stream (payload w)).filterMap event := by
  rw [Layout.stream,payload,List.filterMap_flatMap,List.flatMap_map,List.flatMap_map]
  rfl

theorem direct_outline (w : Word) (d : Surface.Document) (h : direct w = some d) :
    (w.map project).all live = true ∧
    (w.map project).flatMap edges = Surface.outline d.trees := by
  rw [live_iff,edges_eq]
  unfold direct decodePackets at h
  split at h
  · contradiction
  · rename_i no
    rw [Bool.eq_false_iff.mpr no]
    have e : Layout.stream (payload w) = encode d := (decode_iff _ _).mp h
    rw [e,events_encode]
    exact ⟨rfl,rfl⟩

theorem tree_sound (w : Word) (h : treeChoice w) :
    Control.agrees Prod.fst fullProbe w := by
  have eq : (w.map project).map Prod.fst = source w := by rw [List.map_map]; rfl
  change query (w.map project) = Stage.status (source w)
  unfold treeChoice represents at h
  split at h
  · rename_i fit
    have ok : Packed (source w) := by
      simpa only [Packed,Fits,payload,source,List.length_map] using fit
    obtain ⟨yes,ev⟩ := direct_outline w _ h
    rw [← query_shape (source w)]
    simp only [query,yes,eq,ev,shape_source,shape_edges,(shape_live _).mpr ok,if_true]
  · rename_i no
    have notPacked : ¬ Packed (source w) := by
      simpa only [Packed,Fits,payload,source,List.length_map] using no
    have off := Bool.eq_false_iff.mpr (mt (status_packed _) notPacked)
    simp only [query,live_iff,h,Bool.not_true,Bool.false_and,off]

theorem tree_separation : ¬ IG.Indexed treeChoice ∧ ¬ MCFL treeChoice := by
  apply lower Prod.fst fullProbe tree_sound
  intro xs _
  exact ⟨_,((decompose _).mp ⟨xs,rfl⟩).2.2,source_eq xs⟩

/-- Transplant the role column while keeping the other two. -/
def replace (w : Word) (rs : List Role) : Word :=
  (w.zip rs).map (fun (a,r) => (a.1,r,a.2.2))

theorem replace_tracks (w : Word) (rs : List Role) (h : rs.length = w.length) :
    source (replace w rs) = source w ∧ payload (replace w rs) = payload w ∧
    tags (replace w rs) = rs := by
  induction w generalizing rs with
  | nil => simp_all [replace,source,payload,tags]
  | cons a w ih =>
    cases rs with
    | nil => simp at h
    | cons r rs =>
      obtain ⟨e,f,g⟩ := ih rs (by simpa using h)
      change a.1 :: source (replace w rs) = a.1 :: source w ∧
        a.2.2 :: payload (replace w rs) = a.2.2 :: payload w ∧
        r :: tags (replace w rs) = r :: rs
      rw [e,f,g]; exact ⟨rfl,rfl,rfl⟩

theorem test_roles (w : Word) : CM.Sync.roleTest.run w =
    ((source w).zip (tags w)).all (fun a => Role.allowed a.1 a.2) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Role.allowed a.1 a.2.1 && ·) ih

theorem same_roles {v w : Word} (s : source v = source w) (t : tags v = tags w) :
    ownership v ↔ ownership w := by simp only [ownership,s,t]

theorem same_tree {v w : Word} (s : source v = source w) (p : payload v = payload w) :
    treeChoice v ↔ treeChoice w := by simp only [treeChoice,s,p]

theorem transplant {v w : Word} (g : Grammar.accepts w)
    (s : source v = source w) (p : payload v = payload w)
    (a : CM.Sync.roleTest.run v = true) : Grammar.accepts v := by
  have layout : Layout.probe.run v = Layout.probe.run w :=
    congrArg Layout.packetProbe.run p
  have edge : (v.map project).flatMap edges = (w.map project).flatMap edges := by
    rw [edges_eq,edges_eq,p]
  have e : v.flatMap Grammar.events = w.flatMap Grammar.events := by
    rw [List.flatMap_map,List.flatMap_map] at edge
    exact edge
  refine ⟨⟨⟨e.symm ▸ g.1.1.1,layout.trans g.1.1.2⟩,a⟩,?_⟩
  have raw (z : Word) : (z.map project).map Prod.fst = source z := by rw [List.map_map]; rfl
  change query (v.map project) = Stage.status (source v)
  have hw : query (w.map project) = Stage.status (source w) := g.2
  simp only [query,raw,live_iff,edge,p,s] at hw ⊢
  exact hw

def sample := Surface.Machine.program []

theorem independent :
    (∃ v, source v = sample ∧ Grammar.accepts v ∧ ownership v ∧ ¬ treeChoice v) ∧
    (∃ v, source v = sample ∧ Grammar.accepts v ∧ treeChoice v ∧ ¬ ownership v) := by
  let good := annotate sample
  have gh : language good := ⟨sample,rfl⟩
  have raw : source good = sample := source_eq _
  have own := ((decompose _).mp gh).2.1
  have tree := ((decompose _).mp gh).2.2
  have len : good.length = 3 := length_eq _
  constructor
  · let bad := Grammar.counterexample
    let v := replace bad (tags good)
    obtain ⟨s,p,t⟩ := replace_tracks bad (tags good) (by rw [tags,List.length_map,len]; rfl)
    have src : source v = sample := s
    have av : CM.Sync.roleTest.run v = true := by
      rw [test_roles,src,t,← raw,← test_roles]
      exact roleTest_ok _
    refine ⟨v,src,transplant Grammar.strict.1 s p av,
      (same_roles (src.trans raw.symm) t).mpr own,fun h => ?_⟩
    have dc : direct bad = some ⟨[],[]⟩ := rfl
    have tb : treeChoice bad := (same_tree s p).mp h
    have pass : payload bad = payload good := by
      rw [choice_iff _ Grammar.strict.1.1.1.2] at tb
      exact tb.trans (payload_eq sample).symm
    have read : direct good = some ⟨[],[]⟩ := by rw [direct,← pass]; exact dc
    have ok := direct_recovery good ⟨gh,by rw [read]; rfl⟩
    rw [read,raw,Option.some.injEq] at ok
    have h' := Surface.interpret_parse (String.mk sample)
    rw [← ok,sample,Surface.Machine.parse_program] at h'
    cases h'
  · let r : Role := if (tags good).head? = some .plain then .text else .plain
    let rs := List.replicate 3 r
    let v := replace good rs
    obtain ⟨s,p,t⟩ := replace_tracks good rs (by rw [len]; simp [rs])
    have av : CM.Sync.roleTest.run v = true := by
      rw [test_roles,s,raw,t]
      unfold rs r
      split <;> rfl
    refine ⟨v,s.trans raw,transplant (Grammar.necessary _ gh) s p av,
      (same_tree s p).mpr tree,fun h => ?_⟩
    have e : tags good = rs := by
      unfold ownership at own h
      rw [s,t] at h
      exact own.trans h.symm
    have f := congrArg List.head? e
    unfold rs r at f
    split at f
    · rename_i he
      rw [he] at f
      cases f
    · rename_i he
      exact he f

end CM.Sync.Choices
