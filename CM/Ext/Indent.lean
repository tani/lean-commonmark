import CM.Ext.Stack
import CM.BlockProof

/-!
# Marker widths and list indentation

The marker bound applies to the tab-aware block grammar on arbitrary
input. The stack grammar below generates the required continuation
padding in *columns*, normalized from spaces and tabs by endColumn.
It handles arbitrarily many nested items and does not bound the sum of
their widths. It does not
choose between lazy paragraph continuation and container exit.
-/
namespace CM.IG.StackExt
open BlockGrammar

private theorem digits_bound {xs : Chars} {d : Char} {start : Option Nat} {n : Nat}
    (h : derive markerRules xs = some (d,start,n)) : n ≤ 9 := by
  simp only [derive, markerRules, rule, List.findSome?_cons] at h
  split at h
  · rename_i a ha
    cases h
    obtain ⟨_,_,ha⟩ := Option.bind_eq_some.mp ha
    obtain ⟨_,_,ha⟩ := Option.bind_eq_some.mp ha
    cases ha
    decide
  · split at h
    · rename_i a ha
      cases h
      obtain ⟨_,bound,ha⟩ := Option.bind_eq_some.mp ha
      obtain ⟨_,_,ha⟩ := Option.bind_eq_some.mp ha
      obtain ⟨_,_,ha⟩ := Option.bind_eq_some.mp ha
      obtain ⟨_,_,ha⟩ := Option.bind_eq_some.mp ha
      cases ha
      simp [guard] at bound
      exact bound
    · contradiction

theorem marker_width {l : Line} {m : Marker} (h : marker l = some m) :
    0 < m.width ∧ m.width ≤ 17 := by
  refine ⟨(item_progress h).2, ?_⟩
  unfold marker at h
  obtain ⟨⟨d,start,n⟩,mem,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  let q := (l.strip 3).skip (n+1)
  let r := q.strip 5
  let gap := if r.blank || r.col - q.col > 4 then 1 else r.col - q.col
  have e : Marker.mk d start (q.col - l.col + gap) (q.strip gap) = m := Option.some.inj h
  subst m
  have gd : gap ≤ 4 := by
    unfold gap
    split
    · decide
    · rename_i neg
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at neg
      omega
  have hq : q.col = (l.strip 3).col + (n+1) := rfl
  have hi := (strip_spec l 3).2.1
  have hd := digits_bound mem
  dsimp only
  omega

namespace Indent

/-- The range 1..17, encoded as the excess over one. -/
abbrev Width := Fin 17

def columns (w : Width) := w.val + 1

def ofMarker {l : Line} {m : Marker} (h : marker l = some m) : Width :=
  ⟨m.width - 1, by have := marker_width h; omega⟩

theorem ofMarker_columns {l : Line} {m : Marker} (h : marker l = some m) :
    columns (ofMarker h) = m.width :=
  Nat.sub_add_cancel (marker_width h).1

inductive Nonterminal where
  | root | load | rows | pad
  deriving DecidableEq, Repr

inductive Flag where
  | base | frame | width (w : Width)
  deriving DecidableEq, Repr

inductive Token where
  | beginItem (w : Width) | lf | sp | body
  deriving DecidableEq, Repr

abbrev R := Rule Nonterminal Flag Token
def frame (w : Width) : List Flag := [.frame, .width w]

def enter (w : Width) : R :=
  .push .load (frame w) [.inr (.beginItem w), .inl .load]

def spaces (n : Nat) : List Token := List.replicate n .sp

def unwind (w : Width) : R :=
  .pop .pad (frame w) ((spaces (columns w)).map Sum.inr ++ [.inl .pad])

def stop : R := .pop .pad [.base] []

/-- The token alphabet keeps widths finite. Every continuation receives
a fresh stack copy via rows → pad body lf rows. -/
def grammar : Grammar Nonterminal Flag Token where
  start := .root
  rules := [.push .root [.base] [.inl .load],
            .copy .load [.inr .lf, .inl .rows],
            .copy .rows [.inl .pad, .inr .body, .inr .lf, .inl .rows],
            .copy .rows [], stop] ++
           (List.finRange 17).map enter ++ (List.finRange 17).map unwind

def path : List Width → List Flag
  | [] => [.base]
  | w :: ws => frame w ++ path ws

private theorem pad_rule {p q rhs} (h : ⟨.pad,p,q,rhs⟩ ∈ grammar.rules) :
    (p = [.base] ∧ q = [] ∧ rhs = []) ∨
      ∃ w, p = frame w ∧ q = [] ∧ rhs = (spaces (columns w)).map Sum.inr ++ [.inl .pad] := by
  simp [grammar, Rule.copy, Rule.push, Rule.pop, stop, enter, unwind] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨w,_,rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨w,rfl,rfl,rfl⟩

private theorem terminal_expansion (s : List Flag) (ts a : List Token) :
    grammar.Expands s (ts.map Sum.inr ++ [.inl .pad]) a ↔
      ∃ b, a = ts ++ b ∧ grammar.Derives .pad s b := by
  induction ts generalizing a with
  | nil =>
    constructor
    · intro h
      cases h with
      | child d hs =>
        cases hs
        exact ⟨_, List.append_nil _, d⟩
    · rintro ⟨b,rfl,d⟩
      simpa using Grammar.Expands.child d .nil
  | cons t ts ih =>
    constructor
    · intro h
      cases h with
      | terminal rest =>
        obtain ⟨b,rfl,d⟩ := (ih _).mp rest
        exact ⟨b,rfl,d⟩
    · rintro ⟨b,rfl,d⟩
      exact .terminal ((ih _).mpr ⟨b,rfl,d⟩)

private theorem padding_sound {ws : List Width} {a : List Token}
    (hd : grammar.Derives .pad (path ws) a) : a = spaces (ws.map columns).sum := by
  induction ws generalizing a with
  | nil =>
    generalize eq : path [] = s at hd
    cases hd with
    | replace mem children =>
      rcases pad_rule mem with ⟨rfl,rfl,rfl⟩ | ⟨w,rfl,_,_⟩
      · cases children; rfl
      · simp [path, frame] at eq
  | cons w ws ih =>
    generalize eq : path (w :: ws) = s at hd
    cases hd with
    | replace mem children =>
      rcases pad_rule mem with ⟨rfl,rfl,rfl⟩ | ⟨w',rfl,rfl,rfl⟩
      · simp [path, frame] at eq
      · simp [path,frame] at eq
        rcases eq with ⟨rfl,rfl⟩
        obtain ⟨b,rfl,d⟩ := (terminal_expansion _ _ _).mp children
        rw [ih d]
        simp [spaces,List.replicate_append_replicate]

private theorem padding_complete (ws : List Width) :
    grammar.Derives .pad (path ws) (spaces (ws.map columns).sum) := by
  induction ws with
  | nil =>
    exact .replace (g := grammar) (p := [.base]) (q := []) (s := []) (rhs := [])
      (show stop ∈ grammar.rules by simp [grammar]) .nil
  | cons w ws ih =>
    refine .replace (g := grammar) (p := frame w) (q := []) (s := path ws)
      (rhs := ((spaces (columns w)).map Sum.inr ++ [Sum.inl Nonterminal.pad] : Form Nonterminal Token))
      (show unwind w ∈ grammar.rules by
        apply List.mem_append_right
        apply List.mem_map_of_mem
        exact List.mem_iff_getElem.mpr ⟨w.val,by simp,List.getElem_finRange _⟩) ?_
    apply (terminal_expansion _ _ _).mpr
    exact ⟨_, by simp [spaces,List.replicate_append_replicate], ih⟩

/-- Exact column debt for any unbounded nesting depth. -/
theorem padding_iff (ws : List Width) (a : List Token) :
    grammar.compile.Derives (.entry .pad) (path ws) a ↔
      a = spaces (ws.map columns).sum := by
  rw [grammar.derives_iff]
  exact ⟨padding_sound, fun e => e.symm ▸ padding_complete ws⟩

/-- An actual successful call of the existing CommonMark marker rule. -/
structure Parsed where
  line : Line
  result : Marker
  ok : marker line = some result

def Parsed.width (m : Parsed) : Width := ofMarker m.ok

def frames (ms : List Parsed) : Path :=
  (ms.map fun m => Frame.item m.result.width).toArray

private def walk (ms : List Parsed) (start : Line) : View := Id.run do
  let mut l := start
  for frame in frames ms do
    let some p := derive containerRules (frame,l) | return ⟨l,some frame⟩
    l := p
  return ⟨l,none⟩

private theorem walk_cons (m : Parsed) (ms : List Parsed) (l : Line) :
    walk (m :: ms) l =
      match derive containerRules (.item m.result.width,l) with
      | none => ⟨l,some (.item m.result.width)⟩
      | some p => walk ms p := by
  simp only [walk,frames,List.map_cons,List.forIn_toArray,List.forIn_cons]
  cases derive containerRules (.item m.result.width,l) <;> rfl

private theorem width_pos (col : Nat) (c : Char) :
    0 < widthAt col c := by
  unfold widthAt
  split <;> omega

private theorem end_leading (pre : Chars) (col : Nat) : col ≤ endColumn col pre := by
  induction pre generalizing col with
  | nil => exact .refl
  | cons c cs ih => exact Nat.le_trans (Nat.le_add_right col _) (ih (col + widthAt col c))

private theorem end_spaces (pre : Chars) (col n : Nat) :
    endColumn col (List.replicate n ' ' ++ pre) = endColumn (col + n) pre := by
  induction n generalizing col with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, endColumn, ih]
    rw [show col + widthAt col ' ' + n = col + (n + 1) by
      rw [show widthAt col ' ' = 1 from rfl]
      omega]

/-- Even if a tab is split, the remaining indentation leads to the same
absolute column, and the payload is untouched. -/
private theorem strip_leading (pre : Chars) (hs : pre.all space = true)
    {c : Char} (hc : space c = false) (cs : Chars) (col w : Nat) :
    ∃ tail : Chars, tail.all space = true ∧
      (Line.mk (pre ++ c :: cs) col).strip w =
        ⟨tail ++ c :: cs,min (col+w) (endColumn col pre)⟩ ∧
      endColumn (min (col+w) (endColumn col pre)) tail = endColumn col pre := by
  induction pre generalizing col w with
  | nil =>
    refine ⟨[],rfl,?_⟩
    simp [Line.strip,stripColumns,hc,endColumn]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    cases w with
    | zero =>
      refine ⟨t::ts, by simp [hs],?_⟩
      rw [Nat.add_zero, Nat.min_eq_left (end_leading _ _)]
      simp [Line.strip,stripColumns]
    | succ w =>
      rw [endColumn]
      by_cases h : widthAt col t > w+1
      · have le := end_leading ts (col+widthAt col t)
        rw [Nat.min_eq_left (by omega : col+(w+1) ≤ endColumn (col+widthAt col t) ts)]
        refine ⟨List.replicate (widthAt col t - (w+1)) ' ' ++ ts,?_,?_,?_⟩
        · simp [hs,space]
        · simp [Line.strip,stripColumns,h,hs.1]
        · rw [end_spaces, show col+(w+1) + (widthAt col t - (w+1)) = col+widthAt col t by omega]
      · specialize ih hs.2 (col+widthAt col t) (w+1-widthAt col t)
        rw [show col+widthAt col t+(w+1-widthAt col t) = col+(w+1) by omega] at ih
        simpa [Line.strip,stripColumns,h,hs.1] using ih

private theorem walk_iff (ms : List Parsed) (pre : Chars) (hs : pre.all space = true)
    {c : Char} (hc : space c = false) (cs : Chars) (col : Nat) :
    (walk ms ⟨pre ++ c::cs,col⟩ = ⟨⟨c :: cs,endColumn col pre⟩,none⟩ ↔
      endColumn col pre = col + (ms.map (fun m => m.result.width)).sum) ∧
    ((walk ms ⟨pre ++ c::cs,col⟩).missing = none ↔
      col + (ms.map (fun m => m.result.width)).sum ≤ endColumn col pre) := by
  induction ms generalizing pre col with
  | nil =>
    have e : walk [] ⟨pre ++ c::cs,col⟩ = ⟨⟨pre ++ c :: cs,col⟩,none⟩ := rfl
    rw [e]
    cases pre with
    | nil => simp [endColumn]
    | cons t ts =>
      have gt : col < endColumn col (t::ts) :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (width_pos col t)) (end_leading ts _)
      simp [Nat.ne_of_lt gt, Nat.ne_of_gt gt, Nat.le_of_lt gt]
  | cons m ms ih =>
    rw [walk_cons]
    let w := m.result.width
    obtain ⟨tail,ht,eq,ee⟩ := strip_leading pre hs hc cs col w
    by_cases h : col+w ≤ endColumn col pre
    · rw [Nat.min_eq_left h] at eq ee
      have e : derive containerRules (.item w,⟨pre ++ c::cs,col⟩) =
          some ⟨tail ++ c::cs,col+w⟩ := by
        simp [derive,containerRules,rule,eq]
      specialize ih tail ht (col+w)
      rw [ee] at ih
      rw [e]
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using ih
    · rw [Nat.min_eq_right (by omega : endColumn col pre ≤ col+w)] at eq
      have e : derive containerRules (.item w,⟨pre ++ c::cs,col⟩) = none := by
        have ne : endColumn col pre ≠ col+w := by omega
        simp [derive,containerRules,rule,eq,Line.blank,ne]
        exact ⟨c, by simp, hc⟩
      rw [e]
      simp only [List.map_cons,List.sum_cons,View.mk.injEq,Option.some.injEq]
      unfold w at h
      simp
      omega

private theorem path_sum (ms : List Parsed) :
    ((ms.map Parsed.width).reverse.map columns).sum = (ms.map (fun m => m.result.width)).sum := by
  have eq : (ms.map Parsed.width).reverse.map columns =
      (ms.map fun m => m.result.width).reverse := by
    simp [List.map_reverse,Function.comp_def,Parsed.width,ofMarker_columns]
  have last (xs : List Nat) (n : Nat) : (xs ++ [n]).sum = xs.sum + n := by
    induction xs <;> simp [*,Nat.add_assoc]
  have rev (xs : List Nat) : xs.reverse.sum = xs.sum := by
    induction xs with
    | nil => rfl
    | cons i is ih => simp [last,ih,Nat.add_comm]
  rw [eq,rev]

/-- For nested list items, the compiled padding rule recognizes exactly
the column widths at which the real container view reaches the first
nonwhite character. Tabs may span multiple list boundaries. -/
theorem view_tabs_iff (ms : List Parsed) (pre : Chars) (hs : pre.all space = true)
    {c : Char} (hc : space c = false) (cs : Chars) :
    grammar.compile.Derives (.entry .pad) (path (ms.map Parsed.width).reverse)
      (spaces (endColumn 0 pre)) ↔
      view (frames ms) (pre ++ c :: cs) = ⟨⟨c :: cs,endColumn 0 pre⟩,none⟩ := by
  rw [padding_iff]
  have e := (walk_iff ms pre hs hc cs 0).1
  rw [Nat.zero_add] at e
  change _ ↔ walk ms ⟨pre ++ c::cs,0⟩ = _
  rw [e,path_sum]
  exact ⟨fun h => by simpa [spaces] using congrArg List.length h,fun h => congrArg spaces h⟩

/-- Specialization to continuation padding written in spaces. -/
theorem view_iff (ms : List Parsed) (k : Nat) {c : Char} (hc : space c = false)
    (cs : Chars) :
    grammar.compile.Derives (.entry .pad) (path (ms.map Parsed.width).reverse) (spaces k) ↔
      view (frames ms) (List.replicate k ' ' ++ c :: cs) = ⟨⟨c :: cs,k⟩,none⟩ := by
  have e : endColumn 0 (List.replicate k ' ') = k := by
    simpa [endColumn] using end_spaces [] 0 k
  simpa only [e] using view_tabs_iff ms (List.replicate k ' ') (by simp [space]) hc cs

/-- The compiled pad nonterminal derives a prefix of the available columns
exactly when every item frame matches. Excess indentation is permitted. -/
theorem view_prefix_iff (ms : List Parsed) (pre : Chars) (hs : pre.all space = true)
    {c : Char} (hc : space c = false) (cs : Chars) :
    (∃ x y, spaces (endColumn 0 pre) = x ++ y ∧
      grammar.compile.Derives (.entry .pad) (path (ms.map Parsed.width).reverse) x) ↔
      (view (frames ms) (pre ++ c :: cs)).missing = none := by
  have e := (walk_iff ms pre hs hc cs 0).2
  rw [Nat.zero_add] at e
  change _ ↔ (walk ms ⟨pre ++ c::cs,0⟩).missing = _
  rw [e]
  simp only [padding_iff,path_sum]
  constructor
  · rintro ⟨x,y,h,rfl⟩
    have length := congrArg List.length h
    simp [spaces] at length
    omega
  · intro h
    refine ⟨_,spaces (endColumn 0 pre - (ms.map (fun m => m.result.width)).sum),?_,rfl⟩
    simp [spaces,List.replicate_append_replicate,Nat.add_sub_of_le h]

end Indent
end CM.IG.StackExt
