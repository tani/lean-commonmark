import CM.ConjunctiveTracks
import CM.Sync.Meet
import CM.Surface.ProgramIG

/-!
# Synchronous stack traces as finite intersections

A tag at a position may carry a whole finite packet of actions per track.
Every projection is a fixed function of one letter. All tracks and the
regular control test must accept the *same* sequence of tagged letters.
There is no existential projection of a guessed run after intersection.
-/
namespace CM.Sync.Trace
open IG PEG.Finite

inductive Action (F : Type) where
  | idle
  | push (f : F)
  | pop (f : F)
  deriving Repr, DecidableEq

variable {F A : Type}

def run [DecidableEq F] : List F → List (Action F) → Bool
  | s, [] => s.isEmpty
  | s, .idle :: w => run s w
  | s, .push f :: w => run (f::s) w
  | [], .pop _ :: _ => false
  | g::s, .pop f :: w => if g = f then run s w else false

def actions (fs : Domain F) : Domain (Action F) where
  values := .idle :: fs.values.map Action.push ++ fs.values.map Action.pop
  all := by intro a; cases a <;> simp [fs.all]

/-- The auxiliary name lets an ordinary Aho push emit a terminal as
two separate productions. The bottom symbol can only discharge at EOF. -/
inductive Name (F : Type) where
  | init
  | scan
  | pending (f : F)
  deriving Repr, DecidableEq

open Name
abbrev Production (F : Type) := IG.Rule (Name F) (Option F) (Action F)

def row (f : F) : List (Production F) :=
  [.copy scan [.inr (.push f),.inl (.pending f)],
   .push (.pending f) scan (some f),
   .pop scan (some f) [.inr (.pop f),.inl scan]]

def grammar (fs : Domain F) : Grammar (Name F) (Option F) (Action F) where
  start := init
  rules := .push init scan none :: .pop scan none [] ::
    .copy scan [.inr .idle,.inl scan] :: fs.values.flatMap row

private def stack (s : List F) : List (Option F) := s.map some ++ [none]

variable (fs : Domain F)

private theorem row_mem {f : F} {r : Production F} (h : r ∈ row f) :
    r ∈ (grammar fs).rules :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨f,fs.all f,h⟩)))

variable [DecidableEq F]

omit [DecidableEq F] in
private theorem one {s w n} (d : (grammar fs).Derives n s w) :
    (grammar fs).Expands s [.inl n] w := by
  simpa using Grammar.Expands.child d (.nil (s := s))

private theorem complete {s : List F} {w : List (Action F)} (h : run s w = true) :
    (grammar fs).Derives scan (stack s) w := by
  induction w generalizing s with
  | nil =>
    cases s with
    | nil => exact .pop (by simp [grammar]) .nil
    | cons => simp [run] at h
  | cons a w ih =>
    cases a with
    | idle =>
      rw [run] at h
      have d := ih (s := s) h
      exact .copy (by simp [grammar]) (.terminal (one fs d))
    | push f =>
      rw [run] at h
      have d := ih (s := f::s) h
      have p : (grammar fs).Derives (pending f) (stack s) w :=
        .push (row_mem fs (f := f) (by simp [row])) d
      exact .copy (row_mem fs (f := f) (by simp [row])) (.terminal (one fs p))
    | pop f =>
      cases s with
      | nil => simp [run] at h
      | cons k s =>
        by_cases e : k = f
        · subst k; simp [run] at h
          exact .pop (row_mem fs (f := f) (by simp [row])) (.terminal (one fs (ih h)))
        · simp [run,e] at h

private def result : Name F → List (Option F) → List (Action F) → Prop
  | .init, s, w => s = [] → run [] w = true
  | .scan, s, w => ∀ t, s = stack t → run t w = true
  | .pending f, s, w => ∀ t, s = stack t → run (f::t) w = true

private def sequence (s : List (Option F)) :
    Form (Name F) (Action F) → List (Action F) → Prop
  | [], w => w = []
  | .inr a::xs, w => ∃ v, w = a::v ∧ sequence s xs v
  | .inl n::xs, w => ∃ u v, w = u ++ v ∧ result n s u ∧ sequence s xs v

private theorem sound {x s w} (h : (grammar fs).Derives x s w) :
    result x s w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x s w _ => result x s w)
    (motive_2 := fun s rhs w _ => sequence s rhs w)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x rhs s w mem _ ih
    simp [grammar,row] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨f,_,rfl,rfl⟩ <;>
      simp [sequence,result] at ih <;> obtain ⟨v,rfl,d⟩ := ih <;> simpa [result,run] using d
  · intro x y f s w mem _ ih
    simp [grammar,row] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨k,_,rfl,rfl,rfl⟩
    · intro e; subst s; exact ih [] rfl
    · intro t e; subst s; exact ih (k::t) rfl
  · intro x f rhs s w mem _ ih
    simp [grammar,row] at mem
    rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨k,_,rfl,rfl,rfl⟩
    · intro t e
      change w = [] at ih
      subst w
      cases t <;> simp_all [stack,run]
    · simp [sequence,result] at ih
      obtain ⟨v,rfl,d⟩ := ih
      intro t e
      cases t with
      | nil => simp [stack] at e
      | cons a t =>
        change some k :: s = some a :: stack t at e
        simp only [List.cons.injEq,Option.some.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        simp [run,d]
  · intro s; exact rfl
  · intro a rhs s w _ ih; exact ⟨_,rfl,ih⟩
  · intro x rhs s u v _ _ l r; exact ⟨_,_,rfl,l,r⟩

theorem grammar_iff (w : List (Action F)) :
    (grammar fs).Generates w ↔ run [] w = true := by
  exact ⟨fun h => sound fs h rfl,fun h =>
    .push (by simp [grammar]) (complete fs h)⟩

theorem run_padded (w : List A) (act : A → List (Action F)) (s : List F) :
    run s (w.flatMap fun a => .idle :: act a) = run s (w.flatMap act) := by
  have app (u x y : List (Action F)) (e : ∀ t, run t x = run t y) (t : List F) :
      run t (u ++ x) = run t (u ++ y) := by
    induction u generalizing t with
    | nil => exact e t
    | cons a u ih =>
      cases a with
      | pop f => cases t <;> simp [run,ih]
      | _ => simp [run,ih]
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,List.cons_append,run,List.flatMap_cons]
    exact app _ _ _ ih s

/-- Padding the start of each packet with an idle action lets us use the
proved inverse-image construction even on letters whose action is empty. -/
theorem indexed (d : Domain A) (fs : Domain F) (act : A → List (Action F)) :
    Indexed (fun w => run [] (w.flatMap act) = true) := by
  have base : Indexed (fun w => run ([] : List F) w = true) :=
    ⟨_,_,grammar fs,grammar_iff fs⟩
  have h := base.preimage_nonempty (actions fs) d (fun a => .idle :: act a)
    (by intro; simp)
  simpa only [run_padded] using h

/-- A separate alphabet and a fixed finite set of literal action packets
for each stack. There is no hidden choice of packet inside a grammar. -/
structure Track (A : Type) where
  flag : Type
  dec : DecidableEq flag
  flags : Domain flag
  packet : A → List (Action flag)

def Track.accept (c : Track A) (w : List A) : Bool :=
  @run c.flag c.dec [] (w.flatMap c.packet)

theorem Track.indexed (d : Domain A) (c : Track A) :
    Indexed (fun w => c.accept w = true) := by
  letI := c.dec
  exact Trace.indexed d c.flags c.packet

private theorem regular (d : Domain A) (p : Probe A Bool) :
    Indexed (fun w => p.run w = true) := by
  have all : Indexed (fun _ : List A => True) := by
    have h := indexed d (⟨[()],by simp⟩ : Domain Unit) (fun _ => [])
    have e (w : List A) : w.flatMap (fun _ => ([] : List (Action Unit))) = [] := by
      induction w <;> simp_all
    simpa [e,run] using h
  simpa using all.filter p

def valid (p : Probe A Bool) (checks : List (Track A)) (w : List A) : Bool :=
  p.run w && checks.all fun c => c.accept w

theorem finiteMeet (d : Domain A) (p : Probe A Bool) (checks : List (Track A)) :
    IG.FiniteMeet (fun w => valid p checks w = true) := by
  refine ⟨(fun w => p.run w = true) :: checks.map (fun c w => c.accept w = true),?_,?_⟩
  · intro q m
    rcases List.mem_cons.mp m with rfl|e
    · exact regular d p
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp e
      exact Track.indexed d c
  · intro w
    simp [valid]

/-- A sufficient condition allowing a regular filter and arbitrarily many
independent, synchronously visible stacks, fixed before reading the word. -/
theorem of_tracks {L : IG.Lang A} (d : Domain A) (p : Probe A Bool)
    (checks : List (Track A)) (h : ∀ w, L w ↔ valid p checks w = true) :
    IG.FiniteMeet L := by
  have eq : L = fun w => valid p checks w = true := funext fun w => propext (h w)
  rw [eq]
  exact finiteMeet d p checks

open Surface

def kinds : Domain Kind :=
  ⟨Surface.kinds,by intro k; cases k <;> simp [Surface.kinds]⟩

def edge : Edge → Action Kind
  | (true,k) => .push k
  | (false,k) => .pop k

theorem edges_iff (es : List Edge) (s : List Kind) :
    run s (es.map edge) = CIG.Tracks.matchTree s es := by
  induction es generalizing s with
  | nil => simp [run,CIG.Tracks.matchTree]
  | cons e es ih =>
    rcases e with ⟨_|_,k⟩
    · cases s <;> simp [run,edge,ih,CIG.Tracks.matchTree,eq_comm]
    · simp [run,edge,ih,CIG.Tracks.matchTree]

def treeTrack (events : A → List Edge) : Track A :=
  ⟨Kind,inferInstance,kinds,fun a => (events a).map edge⟩

theorem treeTrack_eq (events : A → List Edge) (w : List A) :
    (treeTrack events).accept w = CIG.Tracks.matchTree [] (w.flatMap events) := by
  rw [← edges_iff,List.map_flatMap]
  rfl

theorem tree_indexed (d : Domain A) (events : A → List Edge) :
    Indexed (fun w => CIG.Tracks.matchTree [] (w.flatMap events) = true) := by
  simpa only [treeTrack_eq] using Track.indexed d (treeTrack events)

theorem tree_outline {events : A → List Edge} {w : List A} {ts : List Surface.Tree}
    (h : w.flatMap events = outline ts) : (treeTrack events).accept w = true := by
  rw [treeTrack_eq,h]
  simpa using CIG.Tracks.blocks ts [] []


/- The definition projection alternates start and end. A backward state
stores the answer for each possible incoming phase of this two-phase test. -/
private def step : Bool → Bool × Bool → Bool × Bool
  | true, p => (p.2,false)
  | false, p => (false,p.1)

private def machine (defs : A → List Bool) : Look.DFA (Bool × Bool) A where
  states := [(false,false),(false,true),(true,false),(true,true)]
  all := by rintro ⟨_|_,_|_⟩ <;> decide
  step a q := (defs a).foldr step q
  eof := (true,false)

private def phases (v : List Bool) :=
  (CIG.Tracks.matchDefs false v,CIG.Tracks.matchDefs true v)

private theorem phase_append (xs ys : List Bool) :
    xs.foldr step (phases ys) = phases (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,ih]
    cases x <;> simp [step,phases,CIG.Tracks.matchDefs]

private theorem machine_eq (defs : A → List Bool) (w : List A) :
    (machine defs).run w = phases (w.flatMap defs) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Look.DFA.run_cons,ih,List.flatMap_cons]
    exact phase_append _ _

def definitionProbe (defs : A → List Bool) : Probe A Bool :=
  Probe.dfa (machine defs) Prod.fst

theorem definitionProbe_eq (defs : A → List Bool) (w : List A) :
    (definitionProbe defs).run w = CIG.Tracks.matchDefs false (w.flatMap defs) :=
  congrArg Prod.fst (machine_eq defs w)

/-- The combination of typed balance and alternating definition tags
needs just *one* ordinary indexed grammar, even on bundled letters. -/
theorem structure_indexed (d : Domain A) (events : A → List Edge) (defs : A → List Bool) :
    Indexed (fun w => CIG.Tracks.matchTree [] (w.flatMap events) = true ∧
      CIG.Tracks.matchDefs false (w.flatMap defs) = true) := by
  simpa only [definitionProbe_eq] using (tree_indexed d events).filter (definitionProbe defs)

private theorem asList {B : Type} (f : A → Option B) (w : List A) :
    w.flatMap (fun a => (f a).toList) = w.filterMap f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases f a <;> rfl

/-- The previously formalised CIG structural test is in fact indexed.
This concerns structural admissibility, not canonical alignment. -/
theorem original_structure_indexed : Indexed CIG.Tracks.grammar.Generates := by
  have h := structure_indexed (⟨alphabet,mem_alphabet⟩ : Domain Letter)
    (fun a => (event a).toList) (fun a => (binding a).toList)
  have e : CIG.Tracks.grammar.Generates = fun w =>
      CIG.Tracks.matchTree [] (events w) = true ∧
      CIG.Tracks.matchDefs false (bindings w) = true := by
    funext w
    apply propext; rw [CIG.Tracks.generates_iff,CIG.Tracks.accept,Bool.and_eq_true]
  rw [e]
  simpa only [events,bindings,asList] using h

end CM.Sync.Trace
