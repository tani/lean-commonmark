import CM.PEGProof

/-!
# The actual lexical PEG admits a finite suffix observer

The grammar in CM.PEG has no recursive calls. This proof includes ordered
choice, negation and greedy star even when its body can succeed at width 0.
A success of positive width carries an arbitrary finite observation of
the *remaining suffix*. Only strict suffixes feed back into the transition.
This makes the star case finite without imposing a repetition bound.

The construction is existential. Neither the observer nor its state table
is used to execute a lexical expression.
-/
namespace CM.PEG.Finite

structure Domain (X : Type) where
  values : List X
  all : ∀ x, x ∈ values

variable {X Y : Type}

def Domain.opt (d : Domain X) : Domain (Option X) :=
  ⟨none :: d.values.map some, by intro x; cases x <;> simp [d.all]⟩

def Domain.prod (a : Domain X) (b : Domain Y) : Domain (X × Y) :=
  ⟨a.values.flatMap (fun x => b.values.map (x,·)), by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,a.all _,List.mem_map.mpr ⟨y,b.all _,rfl⟩⟩⟩

/-- Failure, zero-width success, or success labelled by the strict suffix. -/
abbrev Answer (X : Type) := Option (Option X)

def observe (v : Chars → X) : Result → Answer X
  | none => none
  | some (0,_) => some none
  | some (_+1,z) => some (some (v z))

def finish (here : X) : Answer X → Option X
  | none => none
  | some none => some here
  | some (some x) => some x

def follow : Answer (Option X) → Answer X → Answer X
  | none, _ => none
  | some none, here => here
  | some (some x), _ => x.map some

def loop : Answer (Option X) → Answer X
  | some (some x) => x.map some
  | _ => some none

structure Machine (X : Type) where
  Q : Type
  states : Domain Q
  eof : Q
  step : Char → X → Q → Q
  out : Q → Answer X

def Machine.scan (m : Machine X) (v : Chars → X) : Chars → m.Q
  | [] => m.eof
  | c :: xs => m.step c (v xs) (m.scan v xs)

def Correct (p : PEG) (m : Machine X) : Prop :=
  ∀ (v : Chars → X) xs, m.out (m.scan v xs) = observe v (p.run xs)

def suffix (p : PEG) (v : Chars → X) (xs : Chars) : Option X :=
  (p.run xs).map (fun a => v a.2)

theorem finish_eq (p : PEG) (v : Chars → X) (xs : Chars) :
    finish (v xs) (observe v (p.run xs)) = suffix p v xs := by
  unfold suffix
  cases h : p.run xs with
  | none => rfl
  | some pair =>
    obtain ⟨n,ys⟩ := pair
    cases n with
    | zero =>
      have e : xs = ys := (run_sound p h).2
      subst ys
      rfl
    | succ => rfl

theorem positive (p : PEG) (v : Chars → X) (n : Nat) (xs : Chars) :
    observe v (addCount (n+1) (p.run xs)) = (suffix p v xs).map some := by
  unfold suffix
  cases p.run xs with
  | none => rfl
  | some pair =>
    obtain ⟨m,ys⟩ := pair
    simp [addCount, Nat.succ_add, observe]

theorem seq_step (p q : PEG) (v : Chars → X) (xs : Chars) :
    observe v ((seq p q).run xs) =
    follow (observe (suffix q v) (p.run xs)) (observe v (q.run xs)) := by
  cases hp : p.run xs with
  | none => simp [run, chain,hp,observe,follow]
  | some pair =>
    obtain ⟨n,ys⟩ := pair
    have he : (p.seq q).run xs = addCount n (q.run ys) := by
      cases hq : q.run ys <;> simp [run, chain, hp, hq, addCount]
    rw [he]
    cases n with
    | zero =>
      have e : xs = ys := (run_sound p hp).2
      subst ys
      cases q.run xs <;> simp [addCount,observe,follow]
    | succ n => exact positive q v n ys

theorem star_step (p : PEG) (v : Chars → X) (xs : Chars) :
    observe v ((star p).run xs) = loop (observe (suffix (star p) v) (p.run xs)) := by
  rw [star_unfold]
  cases p.run xs with
  | none => rfl
  | some pair =>
    obtain ⟨n,ys⟩ := pair
    cases n with
    | zero => rfl
    | succ n => exact positive (star p) v n ys

def seqMachine (a : Machine (Option X)) (b : Machine X) : Machine X where
  Q := a.Q × b.Q
  states := a.states.prod b.states
  eof := (a.eof,b.eof)
  step c x qr := (a.step c (finish x (b.out qr.2)) qr.1,b.step c x qr.2)
  out qr := follow (a.out qr.1) (b.out qr.2)

def altMachine (a b : Machine X) : Machine X where
  Q := a.Q × b.Q
  states := a.states.prod b.states
  eof := (a.eof,b.eof)
  step c x qr := (a.step c x qr.1,b.step c x qr.2)
  out qr := a.out qr.1 <|> b.out qr.2

def starMachine (a : Machine (Option X)) : Machine X where
  Q := a.Q
  states := a.states
  eof := a.eof
  step c x q := a.step c (finish x (loop (a.out q))) q
  out q := loop (a.out q)

def negate (a : Machine X) : Machine X :=
  {a with out := fun q => if (a.out q).isNone then some none else none}

theorem machine (p : PEG) (d : Domain X) : ∃ m : Machine X, Correct p m := by
  induction p generalizing X with
  | eps =>
    exact ⟨⟨Unit, ⟨[()], by simp⟩, (), fun _ _ _ => (), fun _ => some none⟩, fun _ _ => rfl⟩
  | test name test =>
    refine ⟨⟨Answer X,d.opt.opt,none,fun c x _ => if test c then some (some x) else none,id⟩,?_⟩
    intro v xs
    cases xs with
    | nil => rfl
    | cons c xs =>
      change (if test c then some (some (v xs)) else none) = _
      cases h : test c <;> simp [run,h,observe]
  | seq p q ip iq =>
    obtain ⟨a,ha⟩ := ip d.opt
    obtain ⟨b,hb⟩ := iq d
    refine ⟨seqMachine a b, ?_⟩
    intro v xs
    have h : (seqMachine a b).scan v xs = (a.scan (suffix q v) xs,b.scan v xs) := by
      induction xs with
      | nil => rfl
      | cons c xs ih =>
        rw [Machine.scan,ih]
        change (a.step c (finish (v xs) (b.out (b.scan v xs))) _,_) = _
        rw [hb,finish_eq]; rfl
    rw [h, seq_step]
    change follow (a.out (a.scan _ xs)) (b.out (b.scan _ xs)) = _
    rw [ha,hb]
  | alt p q ip iq =>
    obtain ⟨a,ha⟩ := ip d
    obtain ⟨b,hb⟩ := iq d
    refine ⟨altMachine a b, ?_⟩
    intro v xs
    have h : (altMachine a b).scan v xs = (a.scan v xs,b.scan v xs) := by
      induction xs with
      | nil => rfl
      | cons c xs ih => rw [Machine.scan,ih]; rfl
    rw [h]
    change (a.out (a.scan v xs) <|> b.out (b.scan v xs)) = _
    rw [ha,hb]
    simp only [run]
    cases p.run xs with
    | none => rfl
    | some z => obtain ⟨n,ys⟩ := z; cases n <;> rfl
  | star p ip =>
    obtain ⟨a,ha⟩ := ip d.opt
    refine ⟨starMachine a, ?_⟩
    intro v xs
    have h : (starMachine a).scan v xs = a.scan (suffix (star p) v) xs := by
      induction xs with
      | nil => rfl
      | cons c xs ih =>
        rw [Machine.scan,ih]
        change a.step c (finish (v xs) (loop (a.out (a.scan (suffix (star p) v) xs)))) _ = _
        rw [ha,← star_step,finish_eq]; rfl
    rw [h, star_step]
    exact congrArg loop (ha _ _)
  | neg p ip =>
    obtain ⟨a,ha⟩ := ip d
    refine ⟨negate a, ?_⟩
    intro v xs
    have h : (negate a).scan v xs = a.scan v xs := by
      induction xs with
      | nil => rfl
      | cons c xs ih => rw [Machine.scan,ih]; rfl
    rw [h]
    change (if (a.out (a.scan v xs)).isNone then some none else none) = _
    rw [ha]
    simp only [run]
    cases p.run xs with
    | none => rfl
    | some z => obtain ⟨n,ys⟩ := z; cases n <;> rfl

end CM.PEG.Finite
