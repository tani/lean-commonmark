import CM.Ext.Label
import CM.Ext.Language

/-!
# Deciding a link reference at a marked closing bracket

A single marker separates the display (including the brackets) from the
suffix after its closing bracket. The surrounding grammar supplies this
split. The machine verifies full, collapsed and shortcut reference decisions
against a fixed projected store. In particular no unbounded comparison
of suffixes remains. An unmatched full label suppresses the shortcut.
-/
namespace CM.ExtRefs.Marked

open Labels

def whole (xs rest : Chars) : Option Key := do
  let (k,tail) ← readLabel xs
  guard (tail == rest)
  return k

private theorem whole_iff {xs rest : Chars} {k : Key} :
    whole xs rest = some k ↔ label xs = some (k.val,rest) := by
  cases h : label xs with
  | none => simp [whole,readLabel_none h]
  | some r =>
    obtain ⟨u,z⟩ := r
    by_cases e : z = rest
    · subst z
      simp [whole,readLabel_some h,guard,Subtype.ext_iff]
    · simp [whole,readLabel_some h,guard,e]; intro h; contradiction

theorem display (part rest : Chars) :
    whole (part ++ rest) rest = whole part [] := by
  apply Option.ext
  intro k
  change whole _ _ = some k ↔ whole _ _ = some k
  rw [whole_iff,whole_iff]
  constructor
  · intro h
    obtain ⟨w,e,_,ok⟩ := stable h
    rw [List.append_cancel_right e]
    simpa using ok []
  · intro h
    simpa using Labels.append h rest

def clip (xs : Chars) : Option Window :=
  if h : xs.length ≤ 1001 then some ⟨xs,h⟩ else none

theorem clipped (xs : Chars) :
    (clip xs).bind (fun w => whole w.val []) = whole xs [] := by
  unfold clip
  split
  · rfl
  · rename_i h
    cases e : whole xs [] with
    | none => rfl
    | some k =>
      obtain ⟨w,eq,len,_⟩ := stable (whole_iff.mp e)
      exact False.elim (h (by simpa [eq] using len))

def extra (xs : Chars) : Fin 1002 :=
  if xs.take 2 == ['[',']'] then 2 else 0

theorem extra_take (xs : Chars) : extra (xs.take 1001) = extra xs := by
  unfold extra
  rw [List.take_take]
  rfl

/-- The following label takes precedence even if its eventual lookup fails. -/
def request (part : Option Window) (rest : Window) : Answer :=
  match answer rest.val with
  | some q => some q
  | none => (part.bind (fun w => whole w.val [])).map (fun k => (k,extra rest.val))

def window (xs : Chars) : Window := ⟨xs.take 1001,by simp; omega⟩

variable {A N F : Type}

private theorem shape (s : Store A) (raw rest : Chars) :
    reference s raw rest =
    match readLabel rest with
    | some (k,z) => (s k).map (fun a => (a,z))
    | none => (whole raw rest).bind (fun k => (s k).map (fun a => (a,rest.drop (extra rest).val))) := by
  unfold reference whole
  cases h : readLabel rest with
  | some r =>
    obtain ⟨k,z⟩ := r
    cases hs : s k <;> simp [hs]
  | none =>
    cases e : readLabel raw with
    | none => rfl
    | some r =>
      obtain ⟨k,z⟩ := r
      by_cases eq : z = rest
      · subst z
        cases hs : s k with
        | none => simp [hs,guard]
        | some a =>
          simp [hs,guard]
          split
          · rfl
          · rename_i _ reject
            have e : ¬ rest.take 2 = ['[',']'] := by
              cases rest with
              | nil => simp
              | cons c cs =>
                cases cs with
                | nil => simp
                | cons d ds =>
                  simp
                  intro hc hd
                  subst c d
                  exact reject _ rfl
            simp [extra,e]
      · simp [eq,guard]; rfl

theorem request_exact (obs : Target → A) (refs : Refs) (part rest : Chars) :
    ((InlineGrammar.reference ⟨refs,part ++ rest,rest⟩).map (fun r => (obs r.1,r.2))) =
    (request (clip part) (window rest)).bind (fun q =>
      (project obs refs q.1).map (fun a => (a,rest.drop q.2.val))) := by
  rw [project_reference,shape,display,← recover]
  unfold request window
  simp only [answer_take,extra_take,clipped]
  cases answer rest with
  | some q => cases q; rfl
  | none => cases whole part [] <;> rfl

inductive State where
  | suffix (rest : Window)
  | split (part : Option Window) (rest : Window)
  | reject

def push (c : Char) : Option Window → Option Window
  | none => none
  | some xs => clip (c :: xs.val)

theorem push_clip (c : Char) (xs : Chars) : push c (clip xs) = clip (c :: xs) := by
  unfold clip
  split
  · rfl
  · rename_i h
    rw [dif_neg (by simp; omega)]
    rfl

theorem cons_window (c : Char) (xs : Chars) :
    window (c :: (window xs).val) = window (c :: xs) := by
  apply Subtype.ext
  change (c :: xs.take 1001).take 1001 = _
  rw [List.take_succ_cons,List.take_take]
  rfl

def step : Option Char → State → State
  | some c, .suffix z => .suffix (window (c :: z.val))
  | some c, .split p z => .split (push c p) z
  | none, .suffix z => .split (clip []) z
  | _, _ => .reject

noncomputable def dfa : IG.Look.DFA State (Option Char) where
  states := .reject :: (windows.map State.suffix ++
    (none :: windows.map some).flatMap fun p => windows.map (State.split p))
  all s := by
    have hw : ∀ z, z ∈ windows := Labels.machine.all
    cases s with
    | reject => exact List.mem_cons_self
    | suffix z => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (hw z)))
    | split p z =>
      refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p,?_,List.mem_map_of_mem (hw z)⟩))
      cases p with
      | none => exact List.mem_cons_self
      | some w => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hw w))
  step := step
  eof := .suffix (window [])

def mark (part rest : Chars) := part.map some ++ none :: rest.map some

theorem suffix_run (rest : Chars) :
    dfa.run (rest.map some) = .suffix (window rest) := by
  induction rest with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,IG.Look.DFA.run_cons,ih,← cons_window c cs]
    rfl

theorem split_run (part rest : Chars) :
    dfa.run (mark part rest) = .split (clip part) (window rest) := by
  induction part with
  | nil =>
    change dfa.run (none :: rest.map some) = _
    rw [IG.Look.DFA.run_cons,suffix_run]
    rfl
  | cons c cs ih =>
    change dfa.run (some c :: mark cs rest) = _
    rw [IG.Look.DFA.run_cons,ih,← push_clip]
    rfl

private def Represents (w : List (Option Char)) : State → Prop
  | .suffix z => ∃ rest, w = rest.map some ∧ z = window rest
  | .split p z => ∃ part rest, w = mark part rest ∧ p = clip part ∧ z = window rest
  | .reject => True

private theorem represents (w : List (Option Char)) : Represents w (dfa.run w) := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t w ih =>
    rw [IG.Look.DFA.run_cons]
    change Represents _ (step _ _)
    generalize dfa.run w = q at ih ⊢
    cases q with
    | suffix z =>
      obtain ⟨rest,rfl,rfl⟩ := ih
      cases t with
      | none => exact ⟨[],rest,rfl,rfl,rfl⟩
      | some c => exact ⟨c :: rest,rfl,cons_window _ _⟩
    | split p z =>
      obtain ⟨part,rest,rfl,rfl,rfl⟩ := ih
      cases t with
      | none => trivial
      | some c => exact ⟨c :: part,rest,rfl,push_clip _ _,rfl⟩
    | reject => cases t <;> trivial

def allow (s : Store A) (accept : Option A → Bool) : State → Bool
  | .split p z => accept ((request p z).bind (fun q => s q.1))
  | _ => false

noncomputable def compile (s : Store A) (accept : Option A → Bool)
    (g : IG.Grammar N F (Option Char)) : IG.Grammar (IG.Look.Tag N State) F (Option Char) :=
  IG.Look.intersect g dfa (allow s accept)

theorem observe (obs : Target → A) (refs : Refs) (part rest : Chars) :
    (InlineGrammar.reference ⟨refs,part ++ rest,rest⟩).map (fun r => obs r.1) =
    (request (clip part) (window rest)).bind (fun q => project obs refs q.1) := by
  have h := congrArg (Option.map Prod.fst) (request_exact obs refs part rest)
  simp only [Option.map_map,Function.comp_def] at h
  rw [h]
  cases request (clip part) (window rest) with
  | none => rfl
  | some q => simp [Function.comp_def]

/-- The direct scanner omits the finite-state enumeration. -/
def probe (s : Store A) (accept : Option A → Bool) : IG.Probe (Option Char) Bool :=
  ⟨fun w => allow s accept (w.foldr step (.suffix (window []))),
    State,dfa,allow s accept,fun _ => rfl⟩

theorem probe_iff (obs : Target → A) (refs : Refs) (accept : Option A → Bool)
    (w : List (Option Char)) :
    (probe (project obs refs) accept).run w = true ↔
    ∃ part rest, w = mark part rest ∧
      accept ((InlineGrammar.reference ⟨refs,part ++ rest,rest⟩).map (fun r => obs r.1)) = true := by
  change allow _ _ (dfa.run w) = true ↔ _
  constructor
  · intro ok
    have h := represents w
    generalize dfa.run w = q at ok h
    cases q with
    | reject | suffix => simp [allow] at ok
    | split p z =>
      obtain ⟨part,rest,rfl,rfl,rfl⟩ := h
      exact ⟨part,rest,rfl,by rw [observe]; exact ok⟩
  · rintro ⟨part,rest,rfl,ok⟩
    rw [split_run]
    rwa [observe] at ok

/-- The compiled grammar rejects missing or repeated split markers. -/
theorem compile_iff (obs : Target → A) (refs : Refs) (accept : Option A → Bool)
    (g : IG.Grammar N F (Option Char)) (w : List (Option Char)) :
    (compile (project obs refs) accept g).Generates w ↔ g.Generates w ∧
    ∃ part rest, w = mark part rest ∧
      accept ((InlineGrammar.reference ⟨refs,part ++ rest,rest⟩).map (fun r => obs r.1)) = true := by
  rw [compile,IG.Look.intersect_iff]
  exact and_congr_right (fun _ => probe_iff obs refs accept w)

private theorem erase_mark (part rest : Chars) :
    (mark part rest).flatMap Option.toList = part ++ rest := by
  have e (cs : Chars) : (cs.map some).flatMap Option.toList = cs := by
    induction cs <;> simp_all
  simp only [mark,List.flatMap_append,List.flatMap_cons,e]
  rfl

/-- The split marker may also be existentially hidden. The surrounding
language L still selects which positions are candidate closing brackets. -/
theorem indexed {L : IG.Lang (Option Char)} (h : IG.Indexed L)
    (obs : Target → A) (refs : Refs) (accept : Option A → Bool) :
    IG.Indexed (fun xs : Chars => ∃ part rest, xs = part ++ rest ∧ L (mark part rest) ∧
      accept ((InlineGrammar.reference ⟨refs,xs,rest⟩).map (fun r => obs r.1)) = true) := by
  obtain ⟨N,F,g,hg⟩ :=
    (h.filter (probe (project obs refs) accept)).emit Option.toList
  refine ⟨N,F,g,fun xs => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨w,⟨hw,hp⟩,rfl⟩
    obtain ⟨part,rest,rfl,ok⟩ := (probe_iff obs refs accept w).mp hp
    rw [erase_mark]
    exact ⟨part,rest,rfl,hw,ok⟩
  · rintro ⟨part,rest,rfl,hw,ok⟩
    exact ⟨mark part rest,⟨hw,(probe_iff obs refs accept _).mpr ⟨part,rest,rfl,ok⟩⟩,
      erase_mark part rest⟩

end CM.ExtRefs.Marked
