import CM.Inline

/-!
# Finite attributes of emphasis delimiters

Neighbor classification and the original width of a run determine its
flanking roles and residue. The two priority tests on its *current*
remaining width only distinguish zero, one and at least two. These
operations factor through finite domains, even for arbitrarily long runs.
The runtime keeps the full remaining width for repeated subtraction.
-/
namespace CM.ExtDelim
open InlineGrammar

inductive Mark where
  | star | under
  deriving DecidableEq, Repr

def marks : List Mark := [.star, .under]
theorem marks_all (x : Mark) : x ∈ marks := by cases x <;> simp [marks]

def Mark.char : Mark → Char
  | .star => '*'
  | .under => '_'

def mark (c : Char) : Mark := if c == '*' then .star else .under

@[simp] theorem mark_char (x : Mark) : mark x.char = x := by cases x <;> rfl

def Legal (d : Delim) : Prop := d.marker = '*' ∨ d.marker = '_'

theorem legal_marker {d : Delim} (h : Legal d) : (mark d.marker).char = d.marker := by
  rcases h with h | h <;> rw [h] <;> rfl

theorem delimiter_legal (p n : Char) (m : Mark) (w : Nat) :
    Legal (delimiter p m.char n w) := by
  cases m
  · exact .inl rfl
  · exact .inr rfl

theorem residual_legal {a : Delim} (h : Legal a) (k : Nat) :
    Legal {a with left := a.left - k} := h

/-- The actual lexical rule only introduces legal markers. -/
theorem delimiterRule_legal {s t : State} (h : delimiterRule s = some t) :
    ∃ d, t.items = .run d :: s.items ∧ Legal d := by
  unfold delimiterRule at h
  cases e : s.rest with
  | nil => simp [e] at h
  | cons c cs =>
    simp only [e] at h
    obtain ⟨_,guarded,ht⟩ := Option.bind_eq_some.mp h
    obtain rfl := Option.some.inj ht
    refine ⟨_,rfl,?_⟩
    change c = '*' ∨ c = '_'
    by_cases hc : c = '*'
    · exact .inl hc
    · by_cases hu : c = '_'
      · exact .inr hu
      · simp [guard,hc,hu] at guarded

structure Neighbor where
  space : Bool
  punct : Bool
  deriving DecidableEq, Repr

def neighbor (c : Char) : Neighbor := ⟨unicodeSpace c,unicodePunct c⟩

private def bits : List Bool := [false,true]
private theorem bits_all (b : Bool) : b ∈ bits := by cases b <;> simp [bits]

def neighbors : List Neighbor := bits.flatMap fun p => bits.map fun q => ⟨p,q⟩

theorem neighbors_all (x : Neighbor) : x ∈ neighbors :=
  List.mem_flatMap.mpr ⟨_,bits_all x.space,List.mem_map.mpr ⟨_,bits_all x.punct,rfl⟩⟩

def flanking (prev next : Neighbor) : Bool :=
  !next.space && (!next.punct || prev.space || prev.punct)

theorem flank_eq (prev next : Char) : flank prev next = flanking (neighbor prev) (neighbor next) := rfl

structure Summary where
  marker : Mark
  residue : Fin 3
  remaining : Fin 3
  opens : Bool
  closes : Bool
  deriving DecidableEq, Repr

private def trits : List (Fin 3) := [0,1,2]
private theorem trits_all (v : Fin 3) : v ∈ trits := by
  simp only [trits,List.mem_cons,List.not_mem_nil,or_false]
  omega

def summaries : List Summary :=
  marks.flatMap fun m => trits.flatMap fun r => trits.flatMap fun t =>
    bits.flatMap fun a => bits.map fun b => ⟨m,r,t,a,b⟩

theorem summaries_all (x : Summary) : x ∈ summaries :=
  List.mem_flatMap.mpr ⟨_,marks_all x.marker,
    List.mem_flatMap.mpr ⟨_,trits_all x.residue,
    List.mem_flatMap.mpr ⟨_,trits_all x.remaining,
    List.mem_flatMap.mpr ⟨_,bits_all x.opens,List.mem_map.mpr ⟨_,bits_all x.closes,rfl⟩⟩⟩⟩⟩

theorem summary_count : summaries.length = 72 := by decide

def residue (n : Nat) : Fin 3 := ⟨n % 3,Nat.mod_lt _ (by decide)⟩
def clip (n : Nat) : Fin 3 := ⟨min n 2,by omega⟩

def summary (d : Delim) : Summary :=
  ⟨mark d.marker,residue d.width,clip d.left,d.opens,d.closes⟩

def classify (p : Neighbor) (m : Mark) (q : Neighbor) (r t : Fin 3) : Summary :=
  let l := flanking p q
  let b := flanking q p
  ⟨m,r,t,l && (m == .star || !b || p.punct), b && (m == .star || !l || q.punct)⟩

theorem delimiter_eq (p : Char) (m : Mark) (q : Char) (n : Nat) :
    summary (delimiter p m.char q n) =
      classify (neighbor p) m (neighbor q) (residue n) (clip n) := by
  cases m <;> rfl

/-- A finite counter computes a run's initial width attributes. -/
def tick (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (residue (x.1.val+1),clip (x.2.val+1))

theorem tick_eq (n : Nat) :
    tick (residue n,clip n) = (residue (n+1),clip (n+1)) := by
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_add_mod n 3 1
  · simp only [tick,clip]
    omega

def agrees (a b : Summary) : Bool :=
  a.opens && b.closes && a.marker == b.marker &&
  (!(a.closes || b.opens) || (a.residue.val + b.residue.val) % 3 != 0 ||
    (a.residue.val == 0 && b.residue.val == 0))

theorem compatible_eq {a b : Delim} (ha : Legal a) (hb : Legal b) :
    compatible a b = agrees (summary a) (summary b) := by
  have eq : (a.marker == b.marker) = (mark a.marker == mark b.marker) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨congrArg mark,fun h => by rw [← legal_marker ha,← legal_marker hb,h]⟩
  simp only [compatible,agrees,summary,residue,eq,Nat.add_mod a.width b.width 3]

def pair (a b : Summary) : Option Bool :=
  if a.remaining.val ≥ 2 && b.remaining.val ≥ 2 then some true
  else if a.remaining.val ≥ 1 && b.remaining.val ≥ 1 then some false
  else none

theorem pair_eq (a b : Delim) : derive pairRules (a,b) = pair (summary a) (summary b) := by
  simp [derive,pairRules,rule,pair,summary,clip,List.findSome?_cons, Nat.le_min]
  by_cases h : 2 ≤ a.left ∧ 2 ≤ b.left <;> by_cases k : 1 ≤ a.left ∧ 1 ≤ b.left <;> simp [h,k]

/-- Irrecoverable information is left on the runtime stack. A finite
summary predicts the choice, but there is no update of a clipped count
by subtraction in general. -/
theorem no_clip_subtraction :
    ¬ ∃ update : Fin 3 → Fin 3, ∀ n : Nat, update (clip n) = clip (n-1) := by
  rintro ⟨update,h⟩
  have same : clip 2 = clip 3 := rfl
  have neq : clip (2-1) ≠ clip (3-1) := by decide
  exact neq ((h 2).symm.trans ((congrArg update same).trans (h 3)))

end CM.ExtDelim
