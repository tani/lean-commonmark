import CM.Indexed
import CM.Multi

/-!
# Two nine-rule indexed grammars for multiline fences

The shared schema below has two literal spellings. In the raw spelling it
generates an opening tilde run, its line break, zero or more strictly
shorter tilde lines and a final x line. In the tagged spelling the opening
run is aⁿ and each body line is bᵐc. Both grammars are finite lists of Aho
rules. No length comparison is used in a production.
-/
namespace CM.MultiIG
open IG

inductive Sym where
  | start | seed | inc | head | rows | cell
  deriving Repr, DecidableEq

structure Layout where
  a : Char
  b : Char
  c : Char
  sep : Chars
  ending : Chars
  deriving Repr

def rawLayout : Layout := ⟨'~', '~', '\n', ['\n'], ['x','\n']⟩
def taggedLayout : Layout := ⟨'a', 'b', 'c', [], []⟩

abbrev R := IG.Rule Sym Unit Char
abbrev G := Grammar Sym Unit Char

variable (l : Layout)

/-- The rightmost branch of the rows rule retains the entire index stack.
The other branch may spend up to all of that copy on a single row. -/
def grammar : G where
  start := .start
  rules := [
    .copy .start [.inr l.a, .inr l.a, .inr l.a, .inl .seed],
    .push .seed .inc (),
    .push .inc .head (),
    .copy .head [.inr l.a, .inl .inc],
    .copy .head (l.sep.map Sum.inr ++ [.inl .rows]),
    .copy .rows [.inl .cell, .inr l.c, .inl .rows],
    .copy .rows (l.ending.map Sum.inr),
    .pop .cell () [.inr l.b, .inl .cell],
    .copy .cell [] ]

def raw := grammar rawLayout
def tagged := grammar taggedLayout

def row (m : Nat) : Chars := List.replicate m l.b ++ [l.c]
def body (ms : List Nat) : Chars := ms.flatMap (row l) ++ l.ending
def spell (n : Nat) (ms : List Nat) : Chars :=
  List.replicate n l.a ++ l.sep ++ body l ms

def language (w : Chars) : Prop :=
  ∃ n ms, w = spell l n ms ∧ 3 ≤ n ∧ ∀ m ∈ ms, m < n

private def growing (height : Nat) (w : Chars) : Prop :=
  ∃ i ms, w = spell l i ms ∧ ∀ m ∈ ms, m ≤ height + i

private def meaning : Sym → Nat → Chars → Prop
  | .start, h, w => h = 0 → language l w
  | .seed, h, w => growing l (h+2) w
  | .inc, h, w => growing l (h+1) w
  | .head, h, w => growing l h w
  | .rows, h, w => ∃ ms, w = body l ms ∧ ∀ m ∈ ms, m ≤ h
  | .cell, h, w => ∃ m ≤ h, w = List.replicate m l.b

private def sequence (height : Nat) : Form Sym Char → Chars → Prop
  | [], w => w = []
  | .inr a :: rhs, w => ∃ v, w = a :: v ∧ sequence height rhs v
  | .inl x :: rhs, w =>
      ∃ u v, w = u ++ v ∧ meaning l x height u ∧ sequence height rhs v

private theorem seq_literals (h : Nat) (ts : Chars) (rhs : Form Sym Char) (w : Chars) :
    sequence l h (ts.map Sum.inr ++ rhs) w ↔
      ∃ v, w = ts ++ v ∧ sequence l h rhs v := by
  induction ts generalizing w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, sequence, ih]
    constructor
    · rintro ⟨_,rfl,v,rfl,hv⟩
      exact ⟨v,rfl,hv⟩
    · rintro ⟨v,rfl,hv⟩
      exact ⟨_,rfl,_,rfl,hv⟩

private theorem single (h : Nat) (x : Sym) (w : Chars) :
    sequence l h [.inl x] w ↔ meaning l x h w := by
  simp [sequence]

private theorem copy_sound {x rhs h w}
    (mem : IG.Rule.copy x rhs ∈ (grammar l).rules) (q : sequence l h rhs w) :
    meaning l x h w := by
  simp [grammar] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [sequence, meaning, growing] at q
    rintro rfl
    obtain ⟨_,rfl,_,rfl,_,rfl,_,_,rfl,⟨i,ms,rfl,bound⟩,rfl⟩ := q
    refine ⟨i+3,ms,?_,by omega,?_⟩
    · simp [spell, List.replicate_succ]
    · intro m hm; specialize bound m hm; omega
  · rw [sequence] at q
    obtain ⟨v,rfl,hh⟩ := q
    obtain ⟨i,ms,rfl,bound⟩ := (single _ _ _ _).mp hh
    refine ⟨i+1,ms,?_,?_⟩
    · simp [spell, List.replicate_succ]
    · intro m hm; specialize bound m hm; omega
  · rw [seq_literals] at q
    obtain ⟨v,rfl,hv⟩ := q
    obtain ⟨ms,rfl,bound⟩ := (single _ _ _ _).mp hv
    exact ⟨0,ms,rfl, bound⟩
  · rw [sequence] at q
    obtain ⟨u,v,rfl,⟨m,hmu,rfl⟩,hv⟩ := q
    rw [sequence] at hv
    obtain ⟨v,rfl,hv⟩ := hv
    obtain ⟨ms,rfl,bound⟩ := (single _ _ _ _).mp hv
    refine ⟨m :: ms,?_,?_⟩
    · simp [body, row]
    · simpa using And.intro hmu bound
  · rw [← List.append_nil (l.ending.map Sum.inr), seq_literals] at q
    obtain ⟨v,rfl,hv⟩ := q
    have : v = [] := hv
    exact ⟨[], by simp [this, body], by simp⟩
  · exact ⟨0,Nat.zero_le _,q⟩

theorem sound {w} (d : (grammar l).Generates w) : language l w := by
  suffices h : meaning l .start 0 w from h rfl
  refine Grammar.Derives.rec
    (motive_1 := fun x s u _ => meaning l x s.length u)
    (motive_2 := fun s rhs u _ => sequence l s.length rhs u)
    ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro x rhs s u mem _ ih; exact copy_sound l mem ih
  · intro x y f s u mem _ ih
    simp [grammar] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ih
  · intro x f rhs s u mem _ ih
    simp [grammar] at mem
    obtain ⟨rfl,rfl⟩ := mem
    rw [sequence] at ih
    obtain ⟨v,rfl,hv⟩ := ih
    obtain ⟨m,hm,rfl⟩ := (single _ _ _ _).mp hv
    exact ⟨m+1, Nat.succ_le_succ hm, List.replicate_succ.symm⟩
  · intro; rfl
  · intro _ _ _ _ _ ih; exact ⟨_,rfl,ih⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂; exact ⟨_,_,rfl,ih₁,ih₂⟩

/-- A parametric certificate printer. The bounds are not checked here.
The generic indexed grammar checker enforces them by stack underflow. -/
def cellCert : Nat → List R
  | 0 => [.copy .cell []]
  | m+1 => .pop .cell () [.inr l.b, .inl .cell] :: cellCert m

def rowsCert : List Nat → List R
  | [] => [.copy .rows (l.ending.map Sum.inr)]
  | m :: ms => .copy .rows [.inl .cell, .inr l.c, .inl .rows] ::
      (cellCert l m ++ rowsCert ms)

def headCert : Nat → List Nat → List R
  | 0, ms => .copy .head (l.sep.map Sum.inr ++ [.inl .rows]) :: rowsCert l ms
  | i+1, ms => .copy .head [.inr l.a, .inl .inc] :: .push .inc .head () :: headCert i ms

def cert (n : Nat) (ms : List Nat) : List R :=
  .copy .start [.inr l.a, .inr l.a, .inr l.a, .inl .seed] ::
    .push .seed .inc () :: .push .inc .head () :: headCert l (n-3) ms

private theorem literal_check (ts : Chars) (p : List R) (s : List Unit)
    (q : Grammar.Pending Sym Unit Char) (w : Chars) :
    (grammar l).checkFrom p (Grammar.instantiate s (ts.map Sum.inr) ++ q) (ts ++ w) =
      (grammar l).checkFrom p q w := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    change (grammar l).checkFrom p (.inr a :: _) (a :: _) = _
    unfold Grammar.checkFrom
    rw [Grammar.checkFromBy]
    rw [decide_eq_true (Eq.refl a), Bool.true_and]; exact ih

private theorem cell_check (m : Nat) (s : List Unit) (hs : m ≤ s.length)
    (p : List R) (q : Grammar.Pending Sym Unit Char) (w : Chars) :
    (grammar l).checkFrom (cellCert l m ++ p) (.inl (.cell,s) :: q)
        (List.replicate m l.b ++ w) =
      (grammar l).checkFrom p q w := by
  induction m generalizing s with
  | zero => simp [cellCert, Grammar.checkFrom, Grammar.checkFromBy, grammar, Grammar.instantiate]
  | succ m ih =>
    cases s with
    | nil => simp at hs
    | cons f s =>
      specialize ih s (Nat.le_of_succ_le_succ hs)
      simpa [cellCert, Grammar.checkFrom, Grammar.checkFromBy, grammar,
        Grammar.instantiate, List.replicate_succ] using ih

private theorem rows_check (ms : List Nat) (s : List Unit)
    (bound : ∀ m ∈ ms, m ≤ s.length) :
    (grammar l).checkFrom (rowsCert l ms) [.inl (.rows,s)] (body l ms) = true := by
  induction ms with
  | nil =>
    rw [rowsCert, Grammar.checkFrom, Grammar.checkFromBy]
    have ok : IG.Rule.copy .rows (l.ending.map Sum.inr) ∈ (grammar l).rules := by simp [grammar]
    rw [decide_eq_true ok, Bool.true_and, decide_eq_true (Eq.refl Sym.rows), Bool.true_and]
    have H := (literal_check l l.ending [] s [] []).trans (by rw [Grammar.checkFrom, Grammar.checkFromBy] : (grammar l).checkFrom [] [] [] = true)
    rw [List.append_nil l.ending] at H
    exact H
  | cons m ms ih =>
    have hb := bound m (by simp)
    specialize ih (fun n hn => bound n (by simp [hn]))
    rw [rowsCert, Grammar.checkFrom, Grammar.checkFromBy]
    have ok : IG.Rule.copy .rows [.inl .cell, .inr l.c, .inl .rows] ∈ (grammar l).rules := by simp [grammar]
    rw [decide_eq_true ok, Bool.true_and, decide_eq_true (Eq.refl Sym.rows), Bool.true_and]
    have eq : body l (m :: ms) = List.replicate m l.b ++ l.c :: body l ms := by simp [body, row]
    rw [eq]
    change (grammar l).checkFrom _ (.inl (.cell,s) :: _) _ = _
    rw [cell_check l m s hb]
    change (grammar l).checkFrom (rowsCert l ms) [.inr l.c, .inl (.rows,s)] (l.c :: body l ms) = true
    rw [Grammar.checkFrom, Grammar.checkFromBy.eq_2, decide_eq_true (Eq.refl l.c), Bool.true_and]
    exact ih

private theorem head_check (i : Nat) (ms : List Nat) (s : List Unit)
    (bound : ∀ m ∈ ms, m ≤ s.length + i) :
    (grammar l).checkFrom (headCert l i ms) [.inl (.head,s)] (spell l i ms) = true := by
  induction i generalizing s with
  | zero =>
    rw [headCert, Grammar.checkFrom, Grammar.checkFromBy.eq_3]
    have ok : IG.Rule.copy .head (l.sep.map Sum.inr ++ [.inl .rows]) ∈ (grammar l).rules :=
      by simp [grammar]
    rw [decide_eq_true ok, Bool.true_and, decide_eq_true (Eq.refl Sym.head), Bool.true_and]
    have h := (literal_check l l.sep (rowsCert l ms) s [.inl (.rows,s)] (body l ms)).trans
      (rows_check l ms s bound)
    unfold Grammar.instantiate at *
    rw [List.map_append, List.append_nil]
    exact h
  | succ i ih =>
    specialize ih (() :: s) (by intro m hm; specialize bound m hm; simp; omega)
    have heq : spell l (i+1) ms = l.a :: spell l i ms := by simp [spell, List.replicate_succ]
    rw [heq,headCert, Grammar.checkFrom, Grammar.checkFromBy.eq_3]
    have h₁ : IG.Rule.copy .head [.inr l.a, .inl .inc] ∈ (grammar l).rules := by simp [grammar]
    have h₂ : IG.Rule.push .inc .head () ∈ (grammar l).rules := by simp [grammar]
    simp only [h₁, h₂, decide_true, Bool.true_and, Grammar.instantiate, List.map_cons,
      List.map_nil, Sum.map, Sum.elim, Function.comp_apply, id_eq, List.append_nil, Grammar.checkFromBy]
    exact ih

theorem cert_valid {n : Nat} {ms : List Nat} (hn : 3 ≤ n) (bound : ∀ m ∈ ms, m < n) :
    (grammar l).check (cert l n ms) (spell l n ms) = true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3] at *
  have h := head_check l i ms [(),()] (by intro m hm; specialize bound m hm; simp; omega)
  have h₁ : IG.Rule.copy .start [.inr l.a, .inr l.a, .inr l.a, .inl .seed] ∈ (grammar l).rules :=
    by simp [grammar]
  have h₂ : IG.Rule.push .seed .inc () ∈ (grammar l).rules := by simp [grammar]
  have h₃ : IG.Rule.push .inc .head () ∈ (grammar l).rules := by simp [grammar]
  have eq : spell l (i+3) ms = l.a :: l.a :: l.a :: spell l i ms := by
    simp [spell, List.replicate_succ]
  rw [eq, Grammar.check]
  change (grammar l).checkFrom _ [.inl (.start,[])] _ = _
  simp only [cert, Nat.add_sub_cancel, Grammar.checkFrom, Grammar.checkFromBy, Grammar.instantiate,
    List.map_cons, List.map_nil, Sum.map, Sum.elim, Function.comp_apply, id_eq, List.append_nil, h₁, h₂, h₃, decide_true, Bool.true_and]
  exact h

theorem complete {w} : language l w → (grammar l).Generates w := by
  rintro ⟨n,ms,rfl,hn,bound⟩
  exact (grammar l).check_sound (cert_valid l hn bound)

theorem generates_iff (w : Chars) : (grammar l).Generates w ↔ language l w :=
  ⟨sound l, complete l⟩

theorem raw_iff (w : Chars) : raw.Generates w ↔ Multi.Raw w := by
  rw [raw, generates_iff]
  simp [language, spell, body, row, Multi.Raw, Multi.source, rawLayout, ticks, List.append_assoc]
  rfl

theorem tagged_iff (w : Chars) : tagged.Generates w ↔ Multi.Tagged w := by
  rw [tagged, generates_iff]
  simp [language, spell, body, row, Multi.Tagged, Multi.tagged, taggedLayout]
  rfl

end CM.MultiIG
