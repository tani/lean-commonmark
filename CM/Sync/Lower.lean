import CM.Sync.Shape
import CM.Sync.Regular

/-!
# Two lower bounds, including when lexical payloads are erased

The same finite-state query works for the full graph, the structural
projection, and their restrictions to directly decodable documents.
It also works for any overapproximation which enforces the query.
-/
namespace CM.Sync
open Whole.Lower IG

private def expand (a : ShapeLetter) : Surface.Word :=
  (edges a).map fun e => .inr (.inr e)

private theorem expanded (w : Shape) :
    Surface.events (w.flatMap expand) = w.flatMap edges := by
  unfold Surface.events
  rw [List.filterMap_flatMap]
  have h (a : ShapeLetter) : (expand a).filterMap Surface.event = edges a := by
    rw [expand,List.filterMap_map]
    exact List.filterMap_some
  simp only [h]

private def liftObs {Q : Type} (o : Observer Surface.Letter Q) : Observer ShapeLetter Q :=
  { states := o.states, all := o.all, start := o.start, accept := o.accept
    step := fun q a => (expand a).foldl o.step q }

private theorem lift_run {Q : Type} (o : Observer Surface.Letter Q) (w : Shape) :
    (liftObs o).run w = o.run (w.flatMap expand) := by
  have e (q : Q) : w.foldl (liftObs o).step q = (w.flatMap expand).foldl o.step q := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      rw [List.foldl_cons,ih,List.flatMap_cons,List.foldl_append]; rfl
  exact e _

private def liveTest : Probe ShapeLetter Bool :=
  ⟨fun w => w.all live,by
    let m : Look.DFA Bool ShapeLetter :=
      ⟨[true,false],by intro b; cases b <;> simp,fun a b => live a && b,true⟩
    refine ⟨Bool,m,id,fun w => ?_⟩
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [id_eq] at ih ⊢
      rw [Look.DFA.run_cons,List.all_cons,← ih]⟩

/-- Executable query with a finite-state certificate. -/
def probe : Probe ShapeLetter Bool := ⟨query,by
  obtain ⟨p,hp⟩ := Regular.test (liftObs Surface.observer)
  obtain ⟨q,hq⟩ := Regular.test (liftObs Surface.OnlyCode.read)
  have ep (w : Shape) : p.run w = (w.flatMap edges).all Surface.permitted := by
    apply Bool.eq_iff_iff.mpr
    rw [hp,lift_run]
    exact (Surface.observe _).trans (by rw [expanded])
  have eq (w : Shape) : q.run w = decide (w.flatMap edges = Surface.surround .codeBlock) := by
    apply Bool.eq_iff_iff.mpr
    rw [hq,lift_run,decide_eq_true_eq]
    exact (Surface.OnlyCode.accept_iff _).trans (by rw [expanded])
  let both := liveTest.conj
    (((Regular.pull Prod.fst Templates.isProgram).conj p).disj
      ((Regular.pull Prod.fst Templates.isFence).conj q))
  have e : query = both.run := by
    funext w
    simp only [both,Probe.conj,Probe.disj,Probe.map,Probe.zip,Regular.pull_run,ep,eq]
    rfl
  rw [e]; exact both.finite⟩

/-- A common lower-bound criterion. The language may even omit every
negative instance. Positive coverage is enough. -/
theorem lower {A : Type} {L : Lang A} (raw : A → Char) (p : Probe A Bool)
    (sound : ∀ w, L w → Control.agrees raw p w)
    (cover : ∀ xs, Stage.status xs = true → ∃ w, L w ∧ w.map raw = xs) :
    ¬ Indexed L ∧ ¬ MCFL L := by
  obtain ⟨Q,o,e⟩ := Regular.observer p
  let read := fun a => some (raw a)
  have er (w : List A) : w.filterMap read = w.map raw := by
    induction w <;> simp_all only [List.filterMap_nil,List.map_nil,
      List.filterMap_cons,List.map_cons,read]
  have law (xs : Chars) : o.slice read L xs ↔ Stage.status xs = true := by
    constructor
    · rintro ⟨w,hw,h,r⟩
      rw [er] at r
      rw [← r,← show p.run w = _ from sound w hw]
      exact (e _).mp h
    · intro h
      obtain ⟨w,hw,r⟩ := cover xs h
      refine ⟨w,hw,(e _).mpr ?_,(er _).trans r⟩
      rw [show p.run w = _ from sound w hw,r,h]
  exact ⟨Surface.Machine.annotation_not_indexed L read o
    (fun ops => (law _).trans (Stage.status_program ops)),
    o.not_mcfl read L (fun n ms hn => (law _).trans (Stage.status_fence n ms hn))⟩

def fullProbe : Probe Letter Bool := Regular.pull project probe

theorem sound (w : Word) (h : language w) :
    Control.agrees Prod.fst fullProbe w := by
  obtain ⟨xs,rfl⟩ := h
  change query (shape xs) = Stage.status (source (annotate xs))
  rw [source_eq,query_shape]

theorem shape_sound (w : Shape) (h : shapeLanguage w) :
    Control.agrees Prod.fst probe w := by
  obtain ⟨xs,rfl⟩ := h
  rw [Control.agrees,shape_source]; exact query_shape xs

theorem not_indexed : ¬ Indexed language :=
  (lower _ _ sound (fun xs _ => ⟨_,⟨xs,rfl⟩,source_eq xs⟩)).1

theorem not_mcfl : ¬ MCFL language :=
  (lower _ _ sound (fun xs _ => ⟨_,⟨xs,rfl⟩,source_eq xs⟩)).2

theorem shape_separation : ¬ Indexed shapeLanguage ∧ ¬ MCFL shapeLanguage :=
  lower _ _ shape_sound (fun xs _ => ⟨_,⟨xs,rfl⟩,shape_source xs⟩)

/-- Restriction to canonical annotations whose syntax can be read using
only finite packets, including definition values. -/
def directLanguage (w : Word) := language w ∧ (direct w).isSome = true

theorem direct_separation : ¬ Indexed directLanguage ∧ ¬ MCFL directLanguage := by
  apply lower Prod.fst fullProbe (fun w h => sound w h.1)
  intro xs yes
  refine ⟨_,⟨⟨xs,rfl⟩,?_⟩,source_eq xs⟩
  rw [(direct_iff xs).mpr (status_packed xs yes)]; rfl

theorem direct_recovery (w : Word) (h : directLanguage w) :
    direct w = some (Surface.parse (String.mk (source w))) := by
  obtain ⟨⟨xs,rfl⟩,ok⟩ := h
  rw [source_eq]
  have yes := read_annotate xs
  unfold readTree at yes
  split at yes
  · rename_i overflow
    simp [direct,decodePackets,overflow] at ok
  · exact yes

end CM.Sync
