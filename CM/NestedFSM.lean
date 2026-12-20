import CM.NestedView
import CM.NestedCounts

/-!
# From the regular slice to the unrestricted nested AST query

The DFA accepts the shape (+ SP)* ~~~ LF (SP* x LF)* SP* y LF.
It puts no constraints on the numbers of spaces. The unrestricted query
supplies exactly the missing equalities. Restricting the counter lemma
to accepting paths therefore transfers the ordinary count obstruction.
-/
namespace CM.Nested
namespace DFA

inductive State where
  | start | afterPlus | firstTilde | secondTilde | thirdTilde
  | body | afterX | afterY | done | dead
  deriving DecidableEq, Repr
open State

def step : State → Char → State
  | start, c => if c = '+' then afterPlus else if c = '~' then firstTilde else dead
  | afterPlus, c => if c = ' ' then start else dead
  | firstTilde, c => if c = '~' then secondTilde else dead
  | secondTilde, c => if c = '~' then thirdTilde else dead
  | thirdTilde, c => if c = '\n' then body else dead
  | body, c =>
    if c = ' ' then body
    else if c = 'x' then afterX
    else if c = 'y' then afterY
    else dead
  | afterX, c => if c = '\n' then body else dead
  | afterY, c => if c = '\n' then done else dead
  | done, _ | dead, _ => dead

def run (q : State) (w : Chars) := w.foldl step q

private theorem stuck (w : Chars) : run dead w ≠ done := by
  induction w with
  | nil => decide
  | cons _ _ ih => exact ih

private theorem terminal {w : Chars} (h : run done w = done) : w = [] := by
  cases w with
  | nil => rfl
  | cons _ cs => exact False.elim (stuck cs h)

private theorem need {w : Chars} {q q' : State} (hn : q ≠ done) (c : Char)
    (eq : ∀ x, step q x = if x = c then q' else dead) (h : run q w = done) :
    ∃ u, w = c :: u ∧ run q' u = done := by
  cases w with
  | nil => exact False.elim (hn h)
  | cons x xs =>
    change run (step q x) xs = done at h
    rw [eq] at h
    split at h
    · rename_i e; exact ⟨xs, by rw [e], h⟩
    · exact False.elim (stuck xs h)

private def rows (ms : List Nat) (j : Nat) : Chars :=
  ms.flatMap (fun m => row m 'x' ++ ['\n']) ++ row j 'y' ++ ['\n']

private theorem rows_nil (j : Nat) : rows [] j = List.replicate j ' ' ++ ['y','\n'] := by
  simp [rows,row]

private theorem rows_cons (m : Nat) (ms : List Nat) (j : Nat) :
    rows (m::ms) j = List.replicate m ' ' ++ 'x' :: '\n' :: rows ms j := by
  simp [rows,row,List.append_assoc]

private theorem rows_sound (w : Chars) (h : run body w = done) :
    ∃ ms j, w = rows ms j := by
  match w with
  | [] => cases h
  | x :: xs =>
    change run (step body x) xs = done at h
    by_cases t : x = ' '
    · subst x
      obtain ⟨ms,j,eq⟩ := rows_sound xs h
      rw [eq]
      cases ms with
      | nil => exact ⟨[],j+1,by rw [rows_nil,rows_nil]; rfl⟩
      | cons m ms => exact ⟨(m+1)::ms,j,by rw [rows_cons,rows_cons]; rfl⟩
    by_cases e : x = 'x'
    · subst x
      cases xs with
      | nil => cases h
      | cons c cs =>
        change run (step afterX c) cs = done at h
        by_cases hc : c = '\n'
        · subst c
          obtain ⟨ms,j,rfl⟩ := rows_sound cs h
          exact ⟨0::ms,j,by rw [rows_cons]; rfl⟩
        · simp [step,hc,stuck] at h
    by_cases l : x = 'y'
    · subst x
      obtain ⟨u,rfl,hu⟩ := need (q := afterY) (q' := done) (by decide) '\n' (fun _ => rfl) (w := xs) h
      rw [terminal hu]
      exact ⟨[],0,rfl⟩
    simp [step,t,e,l,stuck] at h

private theorem spaces (n : Nat) (w : Chars) :
    run body (List.replicate n ' ' ++ w) = run body w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem rows_complete (ms : List Nat) (j : Nat) : run body (rows ms j) = done := by
  induction ms with
  | nil => rw [rows_nil, spaces]; rfl
  | cons m ms ih => rw [rows_cons, spaces]; exact ih

private theorem source_eq (n : Nat) (ms : List Nat) (j : Nat) :
    source n ms j = marks n ++ '~' :: '~' :: '~' :: '\n' :: rows ms j := by
  simp [source,header,rows,List.append_assoc]
  rfl

private theorem sound (w : Chars) (h : run start w = done) : Shape w := by
  match w with
  | [] => cases h
  | c :: cs =>
    change run (step start c) cs = done at h
    by_cases t : c = '+'
    · subst c
      cases cs with
      | nil => cases h
      | cons y ys =>
        change run (step afterPlus y) ys = done at h
        by_cases e : y = ' '
        · subst y
          obtain ⟨n,ms,j,rfl⟩ := sound ys h
          exact ⟨n+1,ms,j,rfl⟩
        simp [step,e,stuck] at h
    by_cases v : c = '~'
    · subst c
      obtain ⟨u,rfl,hu⟩ := need (q := firstTilde) (q' := secondTilde) (by decide) '~' (fun _ => rfl) (w := cs) h
      obtain ⟨v,rfl,hv⟩ := need (q' := thirdTilde) (by decide) '~' (fun _ => rfl) hu
      obtain ⟨z,rfl,hz⟩ := need (q' := body) (by decide) '\n' (fun _ => rfl) hv
      obtain ⟨ms,j,rfl⟩ := rows_sound z hz
      exact ⟨0,ms,j,by rw [source_eq]; rfl⟩
    simp [step,t,v,stuck] at h

theorem accepts_iff (w : Chars) : run start w = done ↔ Shape w := by
  refine ⟨sound w, ?_⟩
  rintro ⟨n,ms,j,rfl⟩
  induction n with
  | zero => rw [source_eq]; exact rows_complete ms j
  | succ n ih => exact ih

def counter : Counter Char State where
  states := [start,afterPlus,firstTilde,secondTilde,thirdTilde,body,afterX,afterY,done,dead]
  all := by intro q; cases q <;> simp
  step q t := (step q t, (if t = '+' then 1 else 0) + (if t = 'x' then 1 else 0),
                      if t = ' ' then 1 else 0)
  cap := 1
  bound := by intro _ _; dsimp; split <;> decide

theorem counter_run (q : State) (w : Chars) :
    counter.run q w = (run q w, w.count '+' + w.count 'x', w.count ' ') := by
  induction w generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [Counter.run]
    simp only [counter] at ih ⊢
    rw [ih]
    simp [run, List.count_cons]
    omega

end DFA

open DFA

theorem query_not_mcfl : ¬ Multi.MCFL Query := by
  rintro ⟨g,e⟩
  have finite : ∀ a, ∃ N, ∀ b w, g.Generates w →
      counter.run .start w = (.done,a,b) → b ≤ N := by
    intro a
    refine ⟨a * (2*a+3), ?_⟩
    intro b w hw count
    rw [counter_run,Prod.mk.injEq,Prod.mk.injEq] at count
    obtain ⟨finish, rfl, rfl⟩ := count
    have raw := (raw_query w).mpr ⟨(e w).mp hw, (accepts_iff w).mp finish⟩
    have cell : Image (w.count '+', w.count ' ', w.count 'x') := ⟨w, raw, rfl⟩
    rw [(image_iff _ _ _).mp cell]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨K,hK⟩ := g.bounded counter .start .done finite
  obtain ⟨w,hw,lt⟩ := no_linear_bound K
  obtain ⟨query,shape⟩ := (raw_query w).mp hw
  have path := counter_run .start w
  rw [(accepts_iff w).mpr shape] at path
  exact Nat.not_le_of_gt lt (hK _ _ w ((e w).mpr query) path)

end CM.Nested
