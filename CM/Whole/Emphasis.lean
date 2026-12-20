import CM.Ext.DelimValid
import CM.Ext.Stack
import CM.Ext.Language

/-!
# All emphasis reductions on a tape of inline items

A run of residual width n occupies exactly n index cells. Each cell
records its original role and whether another unit of the same run
follows. A failure branch makes a copy of the current stack, proves
there is no opener, and pushes the unmatched units on the original.
A success branch pops up to the *nearest* compatible run and consumes
one or two cells. A single pair must end the closer if the opener had
more than one cell left. The continuation may close again, at any depth.

The alphabet records the exact sequence of emphasis/strong reductions,
explicit ends of runs, and literal units. Non-run nodes are opaque atoms.
This is the delimiter phase, on items already supplied by the scanner
or a bracket scope. The parser itself keeps its compact integer counts.
-/
namespace CM.Whole.Emphasis
open InlineGrammar ExtDelim IG

abbrev Key := Mark × Fin 3 × Bool × Bool

def role (d : Delim) : Key := (mark d.marker,residue d.width,d.opens,d.closes)

def hit (a k : Key) : Bool :=
  agrees ⟨a.1,a.2.1,0,a.2.2.1,a.2.2.2⟩ ⟨k.1,k.2.1,0,k.2.2.1,k.2.2.2⟩

theorem hit_eq {a d : Delim} (ha : Legal a) (hd : Legal d) :
    hit (role a) (role d) = compatible a d :=
  (compatible_eq ha hd).symm

private def project (s : Summary) : Key := (s.marker,s.residue,s.opens,s.closes)
def keys := summaries.map project
theorem all_keys (k : Key) : k ∈ keys :=
  List.mem_map.mpr ⟨⟨k.1,k.2.1,0,k.2.2.1,k.2.2.2⟩,summaries_all _,rfl⟩

inductive Token where
  | atom | start (k : Key) | literal | emph | strong | stop
  deriving DecidableEq, Repr

inductive Sym where
  | root | scan | close (k : Key) | seek (k : Key)
  | check (k : Key) | put (k : Key) | more (k : Key) | next (k : Key)
  deriving DecidableEq, Repr

abbrev Flag := Option (Key × Bool)
abbrev Word := List Token
abbrev R := StackExt.Rule Sym Flag Token
abbrev Frames := List Flag
abbrev unit (a : Key) (more : Bool) : Flag := some (a,more)
private abbrev N (x : Sym) : Sym ⊕ Token := .inl x
private abbrev T (x : Token) : Sym ⊕ Token := .inr x

private def common (k : Key) : List R := [
  ⟨.close k,[],[],[N (.check k),N (.put k)]⟩,
  ⟨.close k,[],[],[N (.seek k)]⟩,
  ⟨.check k,[none],[],[]⟩,
  ⟨.put k,[],[unit k false],[T .literal,N (.more k)]⟩,
  ⟨.more k,[],[unit k true],[T .literal,N (.more k)]⟩,
  ⟨.more k,[],[],[T .stop,N .scan]⟩,
  ⟨.next k,[],[],[T .stop,N .scan]⟩,
  ⟨.next k,[],[],[N (.close k)]⟩,
  ⟨.scan,[],[],[T (.start k),N (.close k)]⟩
]

private def lookupRules (k a : Key) (b : Bool) : List R :=
  if hit a k then [
    ⟨.seek k,[unit a false],[],[T .emph,N (.next k)]⟩,
    ⟨.seek k,[unit a true],[],[T .emph,T .stop,N .scan]⟩,
    ⟨.seek k,[unit a true,unit a b],[],[T .strong,N (.next k)]⟩
  ] else [
    ⟨.seek k,[unit a b],[],[N (.seek k)]⟩,
    ⟨.check k,[unit a b],[],[N (.check k)]⟩
  ]

noncomputable def source : StackExt.Grammar Sym Flag Token where
  start := .root
  rules := [⟨.root,[],[none],[N .scan]⟩, ⟨.scan,[],[],[]⟩,
      ⟨.scan,[],[],[T .atom,N .scan]⟩] ++
    keys.flatMap fun k => common k ++
      keys.flatMap fun a => [false,true].flatMap fun b => lookupRules k a b

noncomputable def grammar := source.compile

private inductive OK : R → Prop where
  | root : OK ⟨.root,[],[none],[N .scan]⟩
  | done : OK ⟨.scan,[],[],[]⟩
  | atom : OK ⟨.scan,[],[],[T .atom,N .scan]⟩
  | start {k} : OK ⟨.scan,[],[],[T (.start k),N (.close k)]⟩
  | unmatched {k} : OK ⟨.close k,[],[],[N (.check k),N (.put k)]⟩
  | find {k} : OK ⟨.close k,[],[],[N (.seek k)]⟩
  | bottom {k} : OK ⟨.check k,[none],[],[]⟩
  | put {k} : OK ⟨.put k,[],[unit k false],[T .literal,N (.more k)]⟩
  | more {k} : OK ⟨.more k,[],[unit k true],[T .literal,N (.more k)]⟩
  | stop {k} : OK ⟨.more k,[],[],[T .stop,N .scan]⟩
  | last {k} : OK ⟨.next k,[],[],[T .stop,N .scan]⟩
  | again {k} : OK ⟨.next k,[],[],[N (.close k)]⟩
  | single {k a} (e : hit a k = true) :
      OK ⟨.seek k,[unit a false],[],[T .emph,N (.next k)]⟩
  | final {k a} (e : hit a k = true) :
      OK ⟨.seek k,[unit a true],[],[T .emph,T .stop,N .scan]⟩
  | double {k a b} (e : hit a k = true) :
      OK ⟨.seek k,[unit a true,unit a b],[],[T .strong,N (.next k)]⟩
  | skip {k a b} (e : hit a k = false) : OK ⟨.seek k,[unit a b],[],[N (.seek k)]⟩
  | pass {k a b} (e : hit a k = false) : OK ⟨.check k,[unit a b],[],[N (.check k)]⟩

private theorem mem {r : R} : r ∈ source.rules ↔ OK r := by
  have bits (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  simp only [source,List.mem_append,List.mem_flatMap,all_keys,bits,true_and]
  constructor
  · rintro (h | ⟨k,h | ⟨a,b,h⟩⟩)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> constructor
    · simp only [common,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
    · unfold lookupRules at h
      split at h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> constructor <;> assumption
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl <;> constructor <;> simp_all
  · intro h
    cases h with
    | root | done | atom => left; simp
    | start | unmatched | find | bottom | put | more | stop | last | again =>
      rename_i k; right; refine ⟨k,.inl ?_⟩; simp [common]
    | single e | final e =>
      rename_i k a; right; refine ⟨k,.inr ⟨a,false,?_⟩⟩; simp [lookupRules,e]
    | double e | skip e | pass e =>
      rename_i k a b; right; refine ⟨k,.inr ⟨a,b,?_⟩⟩; simp [lookupRules,e]

abbrev D := source.Derives
abbrev E := source.Expands

private theorem inv {x s w} (h : D x s w) :
    ∃ p q l t, s = p ++ t ∧ OK ⟨x,p,q,l⟩ ∧ E (q ++ t) l w := by
  cases h with
  | @replace _ p q l t _ hr he => exact ⟨p,q,l,t,rfl,mem.mp hr,he⟩

private theorem step {x p q l t w} (hr : OK ⟨x,p,q,l⟩)
    (he : E (q ++ t) l w) : D x (p ++ t) w :=
  .replace (mem.mpr hr) he

@[simp] private theorem empty {s w} : E s [] w ↔ w = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

@[simp] private theorem one {s x w} : E s [N x] w ↔ D x s w := by
  constructor
  · intro h; cases h with
    | child l r => cases r; simpa using l
  · intro h; simpa using (StackExt.Grammar.Expands.child h .nil)

@[simp] private theorem letter {s alpha l w} :
    E s (T alpha :: l) w ↔ ∃ v, w = alpha :: v ∧ E s l v := by
  constructor
  · intro h; cases h with
    | terminal t => exact ⟨_,rfl,t⟩
  · rintro ⟨_,rfl,h⟩; exact .terminal h


private def query (k : Key) (s : Frames) (w : Word) (fallback : Word → Prop) : Prop :=
  (∃ u v, w = u ++ v ∧ D (.check k) s u ∧ fallback v) ∨ D (.seek k) s w

private theorem close_eq {k s w} :
    D (.close k) s w ↔ query k s w (D (.put k) s) := by
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok with
    | unmatched =>
      cases a with
      | child h d => exact .inl ⟨_,_,rfl,h,one.mp d⟩
    | find => exact .inr (one.mp a)
  · rintro (⟨u,v,rfl,h,d⟩|h)
    · exact step (t := s) .unmatched (.child h (one.mpr d))
    · exact step (t := s) .find (one.mpr h)

private theorem check_inv {k s w} : D (.check k) s w ↔
    ((∃ ys, s = none :: ys) ∧ w = []) ∨
    (∃ a b ys, s = unit a b :: ys ∧ hit a k = false ∧ D (.check k) ys w) := by
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok with
    | bottom => exact .inl ⟨⟨_,rfl⟩,empty.mp a⟩
    | pass e => exact .inr ⟨_,_,_,rfl,e,one.mp a⟩
  · rintro (⟨⟨ys,rfl⟩,rfl⟩|⟨a,b,ys,rfl,e,h⟩)
    · exact step (t := ys) .bottom .nil
    · exact step (t := ys) (.pass e) (one.mpr h)

private theorem seek_inv {k s w} : D (.seek k) s w ↔
    (∃ a b ys, s = unit a b :: ys ∧ hit a k = false ∧ D (.seek k) ys w) ∨
    (∃ a ys v, s = unit a false :: ys ∧ hit a k = true ∧ w = .emph :: v ∧ D (.next k) ys v) ∨
    (∃ a ys v, s = unit a true :: ys ∧ hit a k = true ∧ w = .emph :: .stop :: v ∧ D .scan ys v) ∨
    (∃ a b ys v, s = unit a true :: unit a b :: ys ∧ hit a k = true ∧
      w = .strong :: v ∧ D (.next k) ys v) := by
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok with
    | skip e => exact .inl ⟨_,_,_,rfl,e,one.mp a⟩
    | single e =>
      obtain ⟨v,rfl,h⟩ := letter.mp a
      exact .inr (.inl ⟨_,_,_,rfl,e,rfl,one.mp h⟩)
    | final e =>
      obtain ⟨v,rfl,h⟩ := letter.mp a
      obtain ⟨u,rfl,h2⟩ := letter.mp h
      exact .inr (.inr (.inl ⟨_,_,_,rfl,e,rfl,one.mp h2⟩))
    | double e =>
      obtain ⟨v,rfl,h⟩ := letter.mp a
      exact .inr (.inr (.inr ⟨_,_,_,_,rfl,e,rfl,one.mp h⟩))
  · rintro (⟨a,b,ys,rfl,e,h⟩|⟨a,ys,v,rfl,e,rfl,h⟩|⟨a,ys,v,rfl,e,rfl,h⟩|⟨a,b,ys,v,rfl,e,rfl,h⟩)
    · exact step (t := ys) (.skip e) (one.mpr h)
    · exact step (t := ys) (.single e) (.terminal (one.mpr h))
    · exact step (t := ys) (.final e) (.terminal (.terminal (one.mpr h)))
    · exact step (t := ys) (.double e) (.terminal (one.mpr h))

private theorem query_none {k w f} : query k [none] w f ↔ f w := by
  unfold query
  simp only [check_inv (s := [none]),seek_inv (s := [none])]
  simp [unit]
  constructor
  · rintro ⟨_,v,rfl,rfl,hv⟩; exact hv
  · intro h; exact ⟨[],w,rfl,rfl,h⟩

private theorem query_skip {k a b ys w f} (e : hit a k = false) :
    query k (unit a b :: ys) w f ↔ query k ys w f := by
  unfold query
  simp only [check_inv (s := unit _ _ :: _),seek_inv (s := unit _ _ :: _)]
  simp [-Prod.exists,-Bool.exists_bool,unit,e,and_assoc]

private theorem query_single {k a ys w f} (e : hit a k = true) :
    query k (unit a false :: ys) w f ↔
      ∃ v, w = .emph :: v ∧ D (.next k) ys v := by
  unfold query
  simp only [check_inv (s := unit _ _ :: _),seek_inv (s := unit _ _ :: _)]
  simp [-Prod.exists,-Bool.exists_bool,unit,e,and_assoc]

private theorem query_double {k a b ys w f} (e : hit a k = true) :
    query k (unit a true :: unit a b :: ys) w f ↔
      (∃ v, w = .emph :: .stop :: v ∧ D .scan (unit a b :: ys) v) ∨
      (∃ v, w = .strong :: v ∧ D (.next k) ys v) := by
  unfold query
  simp only [check_inv (s := unit _ _ :: _),seek_inv (s := unit _ _ :: _)]
  simp [-Prod.exists,-Bool.exists_bool,unit,e,and_assoc]

private theorem next_eq {k s w} : D (.next k) s w ↔
    (∃ v, w = .stop :: v ∧ D .scan s v) ∨ D (.close k) s w := by
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok with
    | last =>
      obtain ⟨v,rfl,d⟩ := letter.mp a
      exact .inl ⟨_,rfl,one.mp d⟩
    | again => exact .inr (one.mp a)
  · rintro (⟨v,rfl,h⟩|h)
    · exact step (t := s) .last (.terminal (one.mpr h))
    · exact step (t := s) .again (one.mpr h)

private theorem more_eq {k s w} : D (.more k) s w ↔
    (∃ v, w = .stop :: v ∧ D .scan s v) ∨
    (∃ v, w = .literal :: v ∧ D (.more k) (unit k true :: s) v) := by
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok with
    | stop =>
      obtain ⟨v,rfl,d⟩ := letter.mp a
      exact .inl ⟨_,rfl,one.mp d⟩
    | more =>
      obtain ⟨v,rfl,d⟩ := letter.mp a
      exact .inr ⟨_,rfl,one.mp d⟩
  · rintro (⟨v,rfl,h⟩|⟨v,rfl,h⟩)
    · exact step (t := s) .stop (.terminal (one.mpr h))
    · exact step (t := s) .more (.terminal (one.mpr h))


def stores (k : Key) (n : Nat) (s : Frames) : Frames :=
  List.replicate n (unit k true) ++ unit k false :: s

def encode : Stack → Frames
  | [] => [none]
  | .node _ :: tail => encode tail
  | .run a :: tail => stores (role a) (a.left-1) (encode tail)

private theorem literal_eq {k s w} : D (.put k) s w ↔ ∃ n v,
    w = List.replicate (n+1) .literal ++ .stop :: v ∧ D .scan (stores k n s) v := by
  have more (s w) : D (.more k) s w ↔ ∃ n v,
      w = List.replicate n .literal ++ .stop :: v ∧
        D .scan (List.replicate n (unit k true) ++ s) v := by
    induction w generalizing s with
    | nil =>
      rw [more_eq]
      simp
    | cons c w ih =>
      rw [more_eq]
      constructor
      · rintro (⟨v,h,d⟩|⟨v,h,d⟩)
        · exact ⟨0,v,h,d⟩
        · cases h
          obtain ⟨n,v,rfl,hd⟩ := (ih _).mp d
          refine ⟨n+1,v,by rw [List.replicate_succ]; rfl,?_⟩
          rw [List.replicate_succ', List.append_assoc]
          exact hd
      · rintro ⟨(_|n),v,h,d⟩
        · exact .inl ⟨v,h,d⟩
        · rw [List.replicate_succ,List.cons_append] at h
          rw [List.replicate_succ',List.append_assoc] at d
          cases h
          exact .inr ⟨_,rfl,(ih _).mpr ⟨n,v,rfl,d⟩⟩
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok
    obtain ⟨u,rfl,h⟩ := letter.mp a
    obtain ⟨n,v,rfl,hd⟩ := (more _ _).mp (one.mp h)
    exact ⟨n,v,by rw [List.replicate_succ]; rfl,hd⟩
  · rintro ⟨n,v,rfl,hd⟩
    rw [List.replicate_succ,List.cons_append]
    exact step (t := s) .put (.terminal (one.mpr ((more _ _).mpr ⟨n,v,rfl,hd⟩)))

private theorem query_miss {a k : Key} (n : Nat) {ys w f} (e : hit a k = false) :
    query k (stores a n ys) w f ↔ query k ys w f := by
  induction n with
  | zero => exact query_skip (b := false) e
  | succ n ih =>
    unfold stores
    rw [List.replicate_succ,List.cons_append,query_skip e]
    exact ih

private theorem query_many {k a : Key} (n : Nat) {ys w f} (e : hit a k = true) :
    query k (stores a (n+1) ys) w f ↔
      (∃ v, w = .emph :: .stop :: v ∧ D .scan (stores a n ys) v) ∨
      (∃ v, w = .strong :: v ∧ D (.next k)
        (if n = 0 then ys else stores a (n-1) ys) v) := by
  cases n with
  | zero => exact query_double (b := false) e
  | succ n =>
    simp only [stores, List.replicate_succ, List.cons_append, Nat.succ_ne_zero,
      ↓reduceIte,Nat.add_sub_cancel]
    exact query_double (b := true) e

def Good (s : Stack) := ∀ a, Item.run a ∈ s → Legal a ∧ 0 < a.left

theorem Good.tail {s : Stack} {x : Item} (h : Good (x :: s)) : Good s :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem Good.node {s : Stack} (h : Good s) (x : Inline) : Good (.node x :: s) :=
  fun a ha => h a (by simpa using ha)

theorem Good.run {s : Stack} (h : Good s) {a : Delim} (ha : Legal a) (hp : 0 < a.left) :
    Good (.run a :: s) := by
  intro b hb
  rcases List.mem_cons.mp hb with eq|tail
  · cases eq; exact ⟨ha,hp⟩
  · exact h b tail

private theorem query_nearest (s : Stack) (d : Delim) (body : List Inline)
    (hs : Good s) (hd : Legal d) (w : Word) (f : Word → Prop) :
    query (role d) (encode s) w f ↔
    match nearest d body s with
    | none => f w
    | some (a,_,rest) =>
      if a.left = 1 then
        ∃ v, w = .emph :: v ∧ D (.next (role d)) (encode rest) v
      else
        (∃ v, w = .emph :: .stop :: v ∧ D .scan (stores (role a) (a.left-2) (encode rest)) v) ∨
        (∃ v, w = .strong :: v ∧ D (.next (role d))
          (if a.left = 2 then encode rest else stores (role a) (a.left-3) (encode rest)) v) := by
  induction s generalizing body with
  | nil => exact query_none
  | cons x s ih =>
    cases x with
    | node v => exact ih (v :: body) hs.tail
    | run a =>
      obtain ⟨ha,hp⟩ := hs a (by simp)
      rw [nearest,encode,← hit_eq ha hd]
      by_cases e : hit (role a) (role d) = true
      · rw [if_pos e]
        simp only
        cases en : a.left with
        | zero => omega
        | succ n =>
          cases n with
          | zero => exact query_single e
          | succ n =>
            simp only [Nat.add_sub_cancel,Nat.succ.injEq,Nat.succ_ne_zero,↓reduceIte]
            exact query_many n e
      · rw [if_neg e,query_miss _ (Bool.eq_false_iff.mpr e)]
        exact ih _ hs.tail


abbrev setLeft (d : Delim) (n : Nat) : Delim := {d with left := n}

def wrap (a : Delim) (body : List Inline) (rest : Stack) (double : Bool) : Stack :=
  let n := if double then 2 else 1
  .node (if double then .strong body else .emph body) ::
    if a.left > n then .run (setLeft a (a.left - n)) :: rest else rest

abbrev Result := Word × Stack
private def markStep (t : Token) (r : Result) : Result := (t :: r.1,r.2)

/-- A trace-producing version of closeRun. The residual closer has n+1 units. -/
def drive (s : Stack) (d : Delim) (n : Nat) : Result :=
  match nearest d [] s with
  | none => (List.replicate (n+1) .literal ++ [.stop],.run (setLeft d (n+1)) :: s)
  | some (a,body,rest) =>
    match n with
    | 0 => ([.emph,.stop],wrap a body rest false)
    | m+1 =>
      if a.left = 1 then markStep .emph (drive (wrap a body rest false) d m)
      else
        match m with
        | 0 => ([.strong,.stop],wrap a body rest true)
        | u+1 => markStep .strong (drive (wrap a body rest true) d u)

private theorem nearest_set (s : Stack) (d : Delim) (n : Nat) (body : List Inline) :
    nearest (setLeft d n) body s = nearest d body s := by
  induction s generalizing body with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | node v => exact ih _
    | run a =>
      have h : compatible a (setLeft d n) = compatible a d := rfl
      simp only [nearest,h,ih]

private theorem good_nearest {s : Stack} (hs : Good s) {d a : Delim} {body rest}
    (hn : nearest d [] s = some (a,body,rest)) :
    Legal a ∧ 0 < a.left ∧ Good rest := by
  generalize ([] : List Inline) = ys at hn
  induction s generalizing ys with
  | nil => contradiction
  | cons x s ih =>
    cases x with
    | node => exact ih hs.tail _ hn
    | run b =>
      rw [nearest] at hn
      split at hn
      · cases hn
        exact ⟨(hs a (by simp)).1,(hs a (by simp)).2,hs.tail⟩
      · exact ih hs.tail _ hn

private theorem wrap_good {a : Delim} {body rest double} (ha : Legal a) (hr : Good rest) :
    Good (wrap a body rest double) := by
  cases double <;> simp only [wrap,Bool.false_eq_true,↓reduceIte] <;> apply Good.node <;> split

  all_goals first | exact hr | apply Good.run hr
  all_goals first | exact ha | dsimp [setLeft]; omega

private theorem pair_one (a d : Delim) (hp : 0 < a.left) :
    derive pairRules (a,setLeft d 1) = some false := by
  simp [derive,pairRules,rule,setLeft,List.findSome?_cons,show a.left ≥ 1 by omega]

private theorem pair_more (a d : Delim) (n : Nat) (hp : 0 < a.left) :
    derive pairRules (a,setLeft d (n+2)) = some (decide (a.left ≠ 1)) := by
  by_cases e : a.left = 1
  · simp [derive,pairRules,rule,setLeft,List.findSome?_cons,e]
  · simp [derive,pairRules,rule,setLeft,List.findSome?_cons,e,show a.left ≥ 2 by omega]

theorem drive_spec (s : Stack) (d : Delim) (n : Nat) (hs : Good s) (hd : Legal d) :
    (drive s d n).2 = closeRun s (setLeft d (n+1)) ∧ Good (drive s d n).2 ∧
      0 < (drive s d n).1.length := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [drive,closeRun,nearest_set s d (n+1) []]
    cases h : nearest d [] s with
    | none =>
      refine ⟨rfl,hs.run hd (Nat.zero_lt_succ _),?_⟩
      simp
    | some a =>
      obtain ⟨a,body,rest⟩ := a
      obtain ⟨ha,hp,hr⟩ := good_nearest hs h
      cases n with
      | zero =>
        simp only [pair_one a d hp]
        exact ⟨rfl,wrap_good ha hr,by decide⟩
      | succ m =>
        simp only [pair_more a d m hp]
        by_cases e : a.left = 1
        · simp only [e,ne_eq,not_true_eq_false,decide_false,↓reduceIte]
          have next := ih m (by omega) (wrap a body rest false) (wrap_good ha hr)
          refine ⟨?_,next.2.1,Nat.zero_lt_succ _⟩
          simpa only [markStep,wrap,e,setLeft,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel,
            Nat.lt_add_of_pos_left (Nat.zero_lt_succ _),show m+1+1>1 by omega] using next.1
        · simp only [if_neg e,decide_eq_true e]
          cases m with
          | zero => exact ⟨rfl,wrap_good ha hr,Nat.zero_lt_succ _⟩
          | succ u =>
            have next := ih u (by omega) (wrap a body rest true) (wrap_good ha hr)
            refine ⟨?_,next.2.1,Nat.zero_lt_succ _⟩
            simpa only [markStep,wrap,setLeft,↓reduceIte,show u+1+1+1>2 by omega,
              show u+1+1+1-2=u+1 by omega] using next.1


private def restStep (s : Stack) (d : Delim) : Nat → Result
  | 0 => ([.stop],s)
  | m+1 => drive s d m

private def Accept (run : Nat → Result) (w : Word) : Prop :=
  ∃ n v, w = (run n).1 ++ v ∧ D .scan (encode (run n).2) v

private theorem next_accept {s d w}
    (ih : D (.close (role d)) (encode s) w ↔ Accept (drive s d) w) :
    D (.next (role d)) (encode s) w ↔ Accept (restStep s d) w := by
  rw [next_eq,ih]
  constructor
  · rintro (⟨v,h,g⟩|⟨n,v,h,g⟩)
    · exact ⟨0,v,h,g⟩
    · exact ⟨n+1,v,h,g⟩
  · rintro ⟨(_|n),v,h,g⟩
    · exact .inl ⟨v,h,g⟩
    · exact .inr ⟨n,v,h,g⟩

private theorem drive_single {s d a body rest}
    (e : nearest d [] s = some (a,body,rest)) (ha : a.left = 1) (n : Nat) :
    drive s d n = markStep .emph (restStep (wrap a body rest false) d n) := by
  cases n <;> rw [drive,e] <;> simp [ha,restStep,markStep]

private theorem drive_many {s d a body rest}
    (e : nearest d [] s = some (a,body,rest)) (ha : a.left ≠ 1) (n : Nat) :
    drive s d (n+1) = markStep .strong (restStep (wrap a body rest true) d n) := by
  cases n <;> rw [drive,e] <;> simp [ha,restStep,markStep]


private theorem encode_one {a : Delim} {body rest} (ha : a.left = 1) :
    encode (wrap a body rest false) = encode rest := by
  simp [wrap,encode,ha]

private theorem encode_many {a : Delim} {body rest} (ha : 2 ≤ a.left) :
    encode (wrap a body rest false) = stores (role a) (a.left-2) (encode rest) ∧
    encode (wrap a body rest true) =
      (if a.left = 2 then encode rest else stores (role a) (a.left-3) (encode rest)) := by
  constructor
  · simp only [wrap, Bool.false_eq_true,↓reduceIte,encode,if_pos (show a.left > 1 by omega)]
    rfl
  · by_cases e : a.left = 2
    · simp [wrap,encode,e]
    · simp only [wrap,↓reduceIte,encode,if_pos (show a.left > 2 by omega),if_neg e]
      rfl

private theorem word_ind {motive : Word → Prop}
    (ind : ∀ w, (∀ v : Word, v.length < w.length → motive v) → motive w)
    (w : Word) : motive w := by
  suffices h : ∀ n, ∀ u : Word, u.length = n → motive u from h _ w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u eq
    exact ind u fun v lt => ih _ (by rw [← eq]; exact lt) _ rfl

private theorem close_iff (s : Stack) (d : Delim) (w : Word) (hs : Good s) (hd : Legal d) :
    D (.close (role d)) (encode s) w ↔ Accept (drive s d) w := by
  induction w using word_ind generalizing s with
  | ind w ih =>
    rw [close_eq,query_nearest s d [] hs hd]
    cases h : nearest d [] s with
    | none =>
      have same (n : Nat) : drive s d n =
          (List.replicate (n+1) .literal ++ [.stop],.run (setLeft d (n+1)) :: s) := by
        rw [drive,h]
      simp only [literal_eq,Accept,same,List.append_assoc,List.singleton_append,encode]
      rfl
    | some r =>
      obtain ⟨a,body,rest⟩ := r
      obtain ⟨ha,hp,hr⟩ := good_nearest hs h
      have after (b : Bool) (v : Word) (lt : v.length < w.length) :
          D (.next (role d)) (encode (wrap a body rest b)) v ↔
          Accept (restStep (wrap a body rest b) d) v :=
        next_accept (ih v lt _ (wrap_good ha hr))
      simp only
      by_cases a1 : a.left = 1
      · rw [if_pos a1, ← encode_one (body := body) a1]
        constructor
        · rintro ⟨v,eq,hh⟩
          obtain ⟨n,t,et,g⟩ := (after false v (by simp [eq])).mp hh
          refine ⟨n,t,?_,?_⟩
          · rw [drive_single h a1,eq,et]; rfl
          · rw [drive_single h a1]; exact g
        · rintro ⟨n,t,eq,g⟩
          rw [drive_single h a1] at eq g
          let v := (restStep (wrap a body rest false) d n).1 ++ t
          have ee : w = .emph :: v := eq
          exact ⟨v,ee,(after false v (by simp [ee])).mpr ⟨n,t,rfl,g⟩⟩
      · obtain ⟨single,double⟩ :=
          encode_many (body := body) (rest := rest) (a := a) (by omega)
        rw [if_neg a1, ← single, ← double]
        constructor
        · rintro (⟨v,eq,g⟩|⟨v,eq,hh⟩)
          · refine ⟨0,v,?_,?_⟩ <;> rw [drive,h]
            · exact eq
            · exact g
          · obtain ⟨n,t,et,g⟩ := (after true v (by simp [eq])).mp hh
            refine ⟨n+1,t,?_,?_⟩
            · rw [drive_many h a1,eq,et]; rfl
            · rw [drive_many h a1]; exact g
        · rintro ⟨(_|n),t,eq,g⟩
          · rw [drive,h] at eq g
            exact .inl ⟨t,eq,g⟩
          · rw [drive_many h a1] at eq g
            let v := (restStep (wrap a body rest true) d n).1 ++ t
            have ee : w = .strong :: v := eq
            exact .inr ⟨v,ee,(after true v (by simp [ee])).mpr ⟨n,t,rfl,g⟩⟩


private theorem scan_inv {s w} : D .scan s w ↔ w = [] ∨
    (∃ v, w = .atom :: v ∧ D .scan s v) ∨
    (∃ k v, w = .start k :: v ∧ D (.close k) s v) := by
  constructor
  · intro prem
    obtain ⟨p,q,l,t,rfl,ok,a⟩ := inv prem
    cases ok with
    | done => exact .inl (empty.mp a)
    | atom =>
      obtain ⟨v,rfl,h⟩ := letter.mp a
      exact .inr (.inl ⟨v,rfl,one.mp h⟩)
    | start =>
      obtain ⟨v,rfl,h⟩ := letter.mp a
      exact .inr (.inr ⟨_,v,rfl,one.mp h⟩)
  · rintro (rfl|⟨v,rfl,h⟩|⟨k,v,rfl,h⟩)
    · exact step (t := s) .done .nil
    · exact step (t := s) .atom (.terminal (one.mpr h))
    · exact step (t := s) .start (.terminal (one.mpr h))

private theorem root_iff (w : Word) : grammar.Generates w ↔ D .scan (encode []) w := by
  rw [grammar,source.compile_iff]
  constructor
  · intro prem
    change D .root [] w at prem
    obtain ⟨p,q,l,t,e,ok,a⟩ := inv prem
    cases ok
    cases e
    exact one.mp a
  · intro h
    exact step (t := []) .root (one.mpr h)

/-- A reduction in document order, retaining both its action tape and
the full result stack with payloads, AST constructors and literal nodes. -/
def replay (s : Stack) : Stack → Result
  | [] => ([],s)
  | .node x :: xs => markStep .atom (replay (.node x :: s) xs)
  | .run d :: xs =>
    let cur := drive s d (d.left-1)
    let tail := replay cur.2 xs
    (.start (role d) :: cur.1 ++ tail.1,tail.2)

private theorem never_close (s : Stack) (d : Delim) (hd : d.closes = false)
    (body : List Inline) : nearest d body s = none := by
  induction s generalizing body with
  | nil => rfl
  | cons x s ih =>
    cases x <;> simp [nearest,compatible,hd,ih]

private theorem drive_reduce (s : Stack) (d : Delim) (hs : Good s)
    (h : Legal d ∧ 0 < d.left) :
    (drive s d (d.left-1)).2 = reduceItem s (.run d) ∧ Good (drive s d (d.left-1)).2 := by
  obtain ⟨he,hg,_⟩ := drive_spec s d (d.left-1) hs h.1
  have eq : setLeft d (d.left-1+1) = d := by
    rw [Nat.sub_add_cancel h.2]
  rw [eq] at he
  refine ⟨he.trans ?_,hg⟩
  cases hd : d.closes with
  | true => simp [reduceItem,hd]
  | false => rw [closeRun,never_close s d hd]; simp [reduceItem,hd]

theorem replay_eq (s xs : Stack) (hs : Good s) (hx : Good xs) :
    (replay s xs).2 = xs.foldl reduceItem s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | node v => exact ih _ (hs.node v) hx.tail
    | run d =>
      obtain ⟨e,h⟩ := drive_reduce s d hs (hx d (by simp))
      simp only [replay,List.foldl_cons]
      rw [ih _ h hx.tail,e]

theorem complete (s xs : Stack) (hs : Good s) (hx : Good xs) :
    D .scan (encode s) (replay s xs).1 := by
  induction xs generalizing s with
  | nil => exact scan_inv.mpr (.inl rfl)
  | cons x xs ih =>
    cases x with
    | node v => exact scan_inv.mpr (.inr (.inl ⟨_,rfl,ih _ (hs.node v) hx.tail⟩))
    | run d =>
      obtain ⟨hd,hp⟩ := hx d (by simp)
      obtain ⟨_,hg,_⟩ := drive_spec s d (d.left-1) hs hd
      refine scan_inv.mpr (.inr (.inr ⟨_,_,rfl,?_⟩))
      exact (close_iff s d _ hs hd).mpr ⟨d.left-1,_,rfl,ih _ hg hx.tail⟩

private def make (k : Key) (n : Nat) : Delim :=
  ⟨k.1.char,k.2.1.val,n+1,k.2.2.1,k.2.2.2⟩

private theorem make_ok (k : Key) (n : Nat) : Legal (make k n) ∧ role (make k n) = k := by
  constructor
  · unfold Legal make
    cases e : k.1 <;> simp [Mark.char]
  · simp [role,make,residue,Nat.mod_eq_of_lt k.2.1.isLt]

private theorem drive_make (k : Key) (n m : Nat) (s : Stack) :
    drive s (make k m) n = drive s (make k 0) n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [drive]
    conv => rhs; rw [drive]
    rw [show nearest (make k m) [] s = nearest (make k 0) [] s from
      nearest_set s (make k 0) (m+1) []]
    cases nearest (make k 0) [] s with
    | none => rfl
    | some z =>
      obtain ⟨a,body,rest⟩ := z
      cases n with
      | zero => rfl
      | succ n =>
        simp only [ih n (by omega)]
        cases n with
        | zero => rfl
        | succ n => simp only [ih n (by omega)]

theorem sound (s : Stack) (w : Word) (hs : Good s) (h : D .scan (encode s) w) :
    ∃ xs : Stack, Good xs ∧ (replay s xs).1 = w := by
  induction w using word_ind generalizing s with
  | ind w ih =>
    rcases scan_inv.mp h with rfl | ⟨v,rfl,g⟩ | ⟨k,v,rfl,g⟩
    · exact ⟨[],fun _ h => by contradiction,rfl⟩
    · obtain ⟨xs,hx,e⟩ := ih v (by simp) _ (hs.node (.text "")) g
      exact ⟨.node (.text "") :: xs,hx.node _,congrArg (Token.atom :: ·) e⟩
    · obtain ⟨hd,eq⟩ := make_ok k 0
      have c : D (.close (role (make k 0))) (encode s) v := eq.symm ▸ g
      obtain ⟨n,t,et,ht⟩ := (close_iff s (make k 0) v hs hd).mp c
      obtain ⟨_,hg,_⟩ := drive_spec s (make k 0) n hs hd
      have lt : t.length < (Token.start k :: v).length := by rw [et]; simp; omega
      obtain ⟨xs,hx,e⟩ := ih t lt _ hg ht
      refine ⟨.run (make k n) :: xs,hx.run (make_ok _ _).1 (Nat.zero_lt_succ n),?_⟩
      change Token.start (role (make k n)) :: (drive s (make k n) n).1 ++
        (replay (drive s (make k n) n).2 xs).1 = _
      rw [(make_ok k n).2,drive_make,e,et,List.cons_append]

/-- The ordinary, finite Aho grammar generates exactly the possible
action sequences for positive residual widths and legal markers. -/
theorem language_iff (w : Word) :
    grammar.Generates w ↔ ∃ xs : Stack, Good xs ∧ (replay [] xs).1 = w := by
  rw [root_iff]
  have e : Good [] := fun _ h => by contradiction
  exact ⟨sound [] w e, fun ⟨xs,hx,h⟩ => h ▸ complete [] xs e hx⟩

def run (items : Stack) : Word × List Inline :=
  let r := replay [] items.reverse
  (r.1,r.2.foldl (fun out t => yieldNode t :: out) [])

theorem run_spec (items : Stack) (h : Good items) :
    grammar.Generates (run items).1 ∧ (run items).2 = resolve items := by
  have hr : Good items.reverse := fun a ha => h a (List.mem_reverse.mp ha)
  refine ⟨(language_iff _).mpr ⟨_,hr,rfl⟩,?_⟩
  simp only [run,resolve,replay_eq [] _ (fun _ h => by contradiction) hr]


private theorem span_length (p : Char → Bool) (xs ys : Chars) :
    ys.length ≤ (List.span.loop p xs ys).1.length := by
  induction xs generalizing ys with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    rw [List.span.loop]
    cases p x
    · simp
    · exact Nat.le_trans (Nat.le_succ _) (ih (x :: ys))

private theorem delimiter_good {s t : State} (h : delimiterRule s = some t) :
    ∃ d, t.items = .run d :: s.items ∧ Legal d ∧ 0 < d.left ∧ d.width = d.left := by
  obtain ⟨d,eq,legal⟩ := delimiterRule_legal h
  refine ⟨d,eq,legal,?_⟩
  unfold delimiterRule at h
  cases e : s.rest with
  | nil => simp [e] at h
  | cons c cs =>
    simp only [e] at h
    obtain ⟨_,_,ht⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj ht
    have e' := (List.cons.inj eq).1
    cases e'
    refine ⟨?_,rfl⟩
    change 0 < ((c :: cs).span (· == c)).1.length
    simp only [List.span,List.span.loop,beq_self_eq_true]
    exact span_length _ _ [c]

/-- On a fresh input tape the original width equals the available width. -/
def Fresh (xs : Stack) : Prop :=
  ∀ d, Item.run d ∈ xs → Legal d ∧ 0 < d.left ∧ d.width = d.left

theorem Fresh.good {xs : Stack} (h : Fresh xs) : Good xs :=
  fun d hd => ⟨(h d hd).1,(h d hd).2.1⟩

theorem Fresh.node {xs : Stack} (h : Fresh xs) (v : Inline) : Fresh (.node v :: xs) :=
  fun a ha => h a (by simpa using ha)

theorem Fresh.run {xs : Stack} (h : Fresh xs) {d : Delim}
    (hd : Legal d) (hp : 0 < d.left) (eq : d.width = d.left) : Fresh (.run d :: xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with e|t
  · cases e; exact ⟨hd,hp,eq⟩
  · exact h a t

theorem Fresh.drop {xs : Stack} (h : Fresh xs) (n : Nat) : Fresh (xs.drop n) :=
  fun a ha => h a (List.mem_of_mem_drop ha)

theorem Fresh.take {xs : Stack} (h : Fresh xs) (n : Nat) : Fresh (xs.take n) :=
  fun a ha => h a (List.mem_of_mem_take ha)

theorem step_fresh {s t : State} (h : derive productions s = some t)
    (hs : Fresh s.items) : Fresh t.items := by
  obtain ⟨before,r,after,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have hr : r ∈ productions := by rw [eq]; simp
  simp only [productions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change escapeRule s = some t at hit
    unfold escapeRule at hit
    split at hit
    · split at hit
      · cases hit; exact hs.node _
      · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
        cases e; exact hs.node _
    · contradiction
  · change entityRule s = some t at hit
    unfold entityRule at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change codeRule s = some t at hit
    unfold codeRule at hit
    split at hit
    · split at hit
      split at hit <;> cases hit <;> exact hs.node _
    · contradiction
  · change autoRule s = some t at hit
    unfold autoRule at hit
    split at hit
    · obtain ⟨⟨_,_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change htmlRule s = some t at hit
    unfold htmlRule at hit
    split at hit
    · obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · obtain ⟨d,eq,hd,hp,full⟩ := delimiter_good hit
    rw [eq]
    exact hs.run hd hp full
  · change openBracket true s = some t at hit
    unfold openBracket at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change openBracket false s = some t at hit
    unfold openBracket at hit
    split at hit
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp hit
      cases e; exact hs.node _
    · contradiction
  · change closeBracket s = some t at hit
    unfold closeBracket at hit
    split at hit
    · split at hit
      · dsimp only at hit
        split at hit
        · cases hit; exact hs.node _
        · split at hit
          · cases hit; exact (hs.drop _).node _
          · cases hit; exact hs.node _
      · contradiction
    · contradiction
  · change breakRule s = some t at hit
    unfold breakRule at hit
    split at hit
    split at hit
    · cases hit; exact hs.node _
    · contradiction
  · change textRule s = some t at hit
    unfold textRule at hit
    split at hit
    · cases hit; exact hs.node _
    · contradiction

theorem derives_fresh {s t : State} (d : InlineGrammar.Derives s t)
    (hs : Fresh s.items) : Fresh t.items := by
  induction d with
  | done => exact hs
  | step h _ ih => exact ih (step_fresh (first_iff.mp h) hs)

theorem scan_fresh (refs : Refs) (src : String) :
    Fresh (scan src.length {refs,rest := src.toList}).items :=
  derives_fresh (scan_derives (Nat.le_refl _)) (fun _ h => by contradiction)


theorem scan_good (refs : Refs) (src : String) :
    Good (scan src.length {refs,rest := src.toList}).items :=
  (scan_fresh refs src).good

/-- Every actual scanner output has one of these IG traces. The instrumented
proof-side computation recovers the exact same full inlines, even for nested
emphasis, unbounded mixed opener widths and unmatched runs. -/
theorem inlines_spec (refs : Refs) (src : String) :
    let items := (scan src.length {refs,rest := src.toList}).items
    grammar.Generates (run items).1 ∧ (run items).2 = inlines refs src :=
  run_spec _ (scan_good refs src)


/-- Read the action tape from the right. The count is only a specification,
the actual filter stores it modulo three. -/
def report : Word → Bool × Nat
  | [] => (true,0)
  | t :: w =>
    let (ok,n) := report w
    match t with
    | .start k => (ok && residue n == k.2.1,0)
    | .atom | .stop => (ok,0)
    | .literal | .emph => (ok,n+1)
    | .strong => (ok,n+2)

def modulo : Look.DFA (Bool × Fin 3) Token where
  states := [false,true].flatMap fun b => ([0,1,2] : List (Fin 3)).map (b,·)
  all := by
    rintro ⟨b,n⟩
    refine List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨n,?_,rfl⟩⟩
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  eof := (true,0)
  step t q := match t with
    | .start k => (q.1 && q.2 == k.2.1,0)
    | .atom | .stop => (q.1,0)
    | .literal | .emph => (q.1,residue (q.2.val+1))
    | .strong => (q.1,residue (q.2.val+2))

theorem modulo_eq (w : Word) :
    modulo.run w = ((report w).1,residue (report w).2) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [Look.DFA.run_cons,ih]
    cases t <;> simp [report,modulo,residue,Nat.mod_add_mod]

private theorem report_drive (s : Stack) (d : Delim) (n : Nat) (w : Word) :
    report ((drive s d n).1 ++ w) = ((report w).1,n+1) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [drive]
    cases nearest d [] s with
    | none =>
      have h (m : Nat) : report (List.replicate m .literal ++ .stop :: w) = ((report w).1,m) := by
        induction m with
        | zero => rfl
        | succ m i => rw [List.replicate_succ,List.cons_append,report,i]
      simpa using h (n+1)
    | some t =>
      obtain ⟨a,b,r⟩ := t
      cases n with
      | zero => rfl
      | succ m =>
        simp only
        split
        · simp only [markStep,List.cons_append,report,ih m (by omega)]
        · cases m with
          | zero => rfl
          | succ n => simp only [markStep,List.cons_append,report,ih n (by omega)]

private theorem report_fresh (s xs : Stack) (h : Fresh xs) :
    (report (replay s xs).1).1 = true := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have t : Fresh xs := fun d e => h _ (List.mem_cons_of_mem _ e)
    cases x with
    | node v => exact ih _ t
    | run d =>
      obtain ⟨_,hp,eq⟩ := h d (by simp)
      simp only [replay,List.cons_append,report,report_drive,ih _ t,Nat.sub_add_cancel hp,
        role,eq,beq_self_eq_true,Bool.and_true]

noncomputable def checked := Look.intersect grammar modulo Prod.fst

private theorem fresh_sound (s : Stack) (w : Word) (hs : Good s)
    (h : D .scan (encode s) w) (ok : (report w).1 = true) :
    ∃ xs : Stack, Fresh xs ∧ (replay s xs).1 = w := by
  induction w using word_ind generalizing s with
  | ind w ih =>
    rcases scan_inv.mp h with rfl | ⟨v,rfl,g⟩ | ⟨k,v,rfl,g⟩
    · exact ⟨[],fun _ h => by contradiction,rfl⟩
    · obtain ⟨xs,hx,e⟩ := ih v (by simp) _ (hs.node (.text "")) g ok
      exact ⟨.node (.text "") :: xs,hx.node _,congrArg (Token.atom :: ·) e⟩
    · simp only [report,Bool.and_eq_true,beq_iff_eq] at ok
      let d : Delim := ⟨k.1.char,(report v).2,(report v).2,k.2.2.1,k.2.2.2⟩
      have hd : Legal d := (make_ok k 0).1
      have eq : role d = k := by simp [d,role,ok.2]
      have c : D (.close (role d)) (encode s) v := by rw [eq]; exact g
      obtain ⟨n,t,et,ht⟩ := (close_iff s d v hs hd).mp c
      obtain ⟨_,hg,_⟩ := drive_spec s d n hs hd
      have lt : t.length < (Token.start k :: v).length := by rw [et]; simp; omega
      have rep := congrArg report et
      rw [report_drive] at rep
      have ht' : (report t).1 = true := by simpa [rep] using ok.1
      have hl : d.left = n+1 := congrArg Prod.snd rep
      obtain ⟨xs,hx,e⟩ := ih t lt _ hg ht ht'
      refine ⟨.run d :: xs,hx.run hd (by omega) rfl,?_⟩
      simp only [replay,List.cons_append,hl,Nat.add_sub_cancel,e,eq,et]

/-- Exact image of complete, fresh role-annotated runs and opaque nodes.
The original mod-three value is now checked against all consumed units. -/
theorem checked_iff (w : Word) :
    checked.Generates w ↔ ∃ xs : Stack, Fresh xs ∧ (replay [] xs).1 = w := by
  rw [checked,Look.intersect_iff,modulo_eq,root_iff]
  have emptyGood : Good [] := fun _ h => by contradiction
  constructor
  · exact fun ⟨h,ok⟩ => fresh_sound [] w emptyGood h ok
  · rintro ⟨xs,h,rfl⟩
    exact ⟨complete [] _ emptyGood h.good,report_fresh _ _ h⟩

theorem checked_inlines (refs : Refs) (src : String) :
    let items := (scan src.length {refs,rest := src.toList}).items
    checked.Generates (run items).1 ∧ (run items).2 = inlines refs src := by
  refine ⟨(checked_iff _).mpr ⟨_,?_,rfl⟩,(inlines_spec refs src).2⟩
  exact fun d hd => scan_fresh refs src d (List.mem_reverse.mp hd)

end CM.Whole.Emphasis
