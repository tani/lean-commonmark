import CM.SpanIG
import CM.Ext.Refs
import CM.Ext.Stack

/-!
# First successful alternatives throughout an inline scan

A token records the trial results on the current suffix and an alleged
winner. The trial vector is computed from raw characters alone, with no
access to the parser's stack or choice. The IG supplies one missing bit:
whether a closing bracket can reach an opener. Its index depth tracks
unresolved brackets even when the link itself falls back to literal text.

A path need only consist of successful individual steps accounting for the
consumed widths. Such a path can choose a later rule while an earlier one
is available. We prove that the pure grammar accepts exactly those paths
passing ordered replay, and that every input has precisely one such action
list. This result assumes the lexical trials and their positions are supplied.
-/
namespace CM.Whole.Priority
open SpanIG InlineGrammar

abbrev Trials := Kind → Bool
abbrev Token := Trials × Kind
abbrev Actions := List (Kind × Nat)

/-- Eligibility before checking the bracket stack. These tests inspect
the source, never the winner or the structure that will be synthesized. -/
def trials (xs : Chars) : Trials
  | .escape => match xs with
    | '\\' :: c :: _ => c == '\n' || asciiPunct c
    | _ => false
  | .entity => xs.head? == some '&' && (entity xs).isSome
  | .code => xs.head? == some '\x60'
  | .auto => xs.head? == some '<' && (autolink xs).isSome
  | .html => xs.head? == some '<' && (rawHtml xs).isSome
  | .delim => xs.head? == some '*' || xs.head? == some '_'
  | .image => xs.head? == some '!' && xs.tail.head? == some '['
  | .link => xs.head? == some '['
  | .close => xs.head? == some ']'
  | .br => (xs.span (· == ' ')).2.head? == some '\n'
  | .text => !xs.isEmpty

def enabled (v : Trials) (active : Bool) (k : Kind) : Bool :=
  v k && (k != .close || active)

def winner (v : Trials) (active : Bool) : Option Kind :=
  priority.find? (enabled v active)

def active (s : State) := !s.brackets.isEmpty

private theorem close_ready (s : State) :
    (closeBracket s).isSome = (s.rest.head? == some ']' && active s) := by
  unfold closeBracket active
  split
  · rename_i after e
    rw [e]
    split
    · rename_i b older h
      rw [h]
      simp only [List.head?_cons,beq_self_eq_true,Bool.true_and,List.isEmpty_cons,Bool.not_false]
      split
      · rfl
      · split <;> rfl
    · rename_i h
      cases he : s.brackets with
      | nil => rfl
      | cons a t => exact False.elim (h _ _ he)
  · rename_i h
    cases he : s.rest with
    | nil => rfl
    | cons c t =>
      have neq : c ≠ ']' := fun eq => h _ (by rw [he,eq])
      simp [neq]

theorem eligibility (s : State) (k : Kind) :
    (perform k s).isSome = enabled (trials s.rest) (active s) k := by
  cases k with
  | close => simpa [enabled,trials,perform] using close_ready s
  | code =>
    change (codeRule s).isSome = _
    unfold codeRule
    split
    · rename_i tail h
      rw [h]
      split
      split <;> rfl
    · rename_i h
      cases he : s.rest with
      | nil => rfl
      | cons c cs =>
        have ne : c ≠ '\x60' := fun e => h _ (by rw [he,e])
        simp [enabled,trials,ne]
  | auto | html | entity =>
    simp only [enabled,trials,perform,autoRule,htmlRule,entityRule]
    split
    · rename_i tail h
      rw [h]
      first
      | cases autolink ('<' :: tail) <;> rfl
      | cases rawHtml ('<' :: tail) <;> rfl
      | cases entity ('&' :: tail) <;> rfl
    · rename_i h
      cases he : s.rest with
      | nil => rfl
      | cons c cs =>
        simp [he] at h
        simp [h]
  | text => cases he : s.rest <;> simp [enabled,trials,perform,textRule,he]
  | br =>
    simp only [enabled,trials,perform,breakRule]
    generalize s.rest.span (fun x => x == ' ') = p
    cases p with
    | mk spaces l =>
      cases l with
      | nil => rfl
      | cons c l =>
        by_cases h : c = '\n'
        · subst c; rfl
        · simp [h]
  | delim =>
    cases he : s.rest with
    | nil => simp [enabled,trials,perform,delimiterRule,he]
    | cons c cs =>
      cases h : (c == '*' || c == '_') <;>
        simp [enabled,trials,perform,delimiterRule,he,h,guard]
  | link | image =>
    cases he : s.rest with
    | nil => simp [enabled,trials,perform,openBracket,he]
    | cons c cs =>
      cases cs with
      | nil => by_cases h : c = '[' <;> simp [enabled,trials,perform,openBracket,he,h,guard]
      | cons d ds =>
        by_cases h : c = '[' <;> by_cases i : d = '[' <;>
          by_cases j : c = '!' <;> simp_all [enabled,trials,perform,openBracket,guard,failure,beq_iff_eq,bne_iff_ne] <;> apply Bool.eq_iff_iff.mpr <;> simp_all [failure]
  | escape =>
    cases he : s.rest with
    | nil => simp [enabled,trials,perform,escapeRule,he]
    | cons c cs =>
      cases cs with
      | nil => simp [enabled,trials,perform,escapeRule,he]
      | cons d ds =>
        by_cases h : c = '\\' <;> by_cases i : d = '\n' <;>
          cases j : asciiPunct d <;> simp_all [enabled,trials,perform,escapeRule,guard,failure,beq_iff_eq,bne_iff_ne] <;> apply Bool.eq_iff_iff.mpr <;> simp_all [failure]


private theorem selected_aux (s t : State) (k : Kind) (ks : List Kind) :
    fireSelected s k ks = some t ↔
    ks.find? (fun j => (perform j s).isSome) = some k ∧ perform k s = some t := by
  induction ks with
  | nil => simp [fireSelected]
  | cons j ks ih =>
    rw [fireSelected,List.find?_cons]
    by_cases h : j = k
    · subst j
      cases e : perform k s <;> simp [e]
    · cases e : perform j s <;> simp [h,e,ih]

theorem selected_iff (s t : State) (k : Kind) :
    fireSelected s k priority = some t ↔
    winner (trials s.rest) (active s) = some k ∧ perform k s = some t := by
  simp only [selected_aux,eligibility,winner]

private theorem selected_entry {s t : State} {k : Kind} {ks : List Kind} :
    fireSelected s k ks = some t ↔
      ks.findSome? (fun j => (perform j s).map (j,·)) = some (k,t) := by
  rw [selected_aux]
  induction ks with
  | nil => simp
  | cons j ks ih =>
    rw [List.findSome?_cons,List.find?_cons]
    cases h : perform j s with
    | none => exact ih
    | some z =>
      change some j = some k ∧ perform k s = some t ↔ some (j,z) = some (k,t)
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,ht⟩; exact ⟨rfl,Option.some.inj (h.symm.trans ht)⟩
      · rintro ⟨rfl,rfl⟩; exact ⟨rfl,h⟩

private theorem erase_kind (s : State) :
    (priority.findSome? (fun j => (perform j s).map (j,·))).map Prod.snd =
      derive productions s := by
  suffices ∀ ks : List Kind, (ks.findSome? (fun k => (perform k s).map (k,·))).map Prod.snd =
      ks.findSome? (fun k => perform k s) from this priority
  intro ks
  induction ks with
  | nil => rfl
  | cons k ks ih => cases e : perform k s <;> simp [e,ih]

theorem first_iff_selected (s t : State) :
    First productions s t ↔ ∃ k, fireSelected s k priority = some t := by
  rw [first_iff,← erase_kind]
  simp only [selected_entry]
  cases h : priority.findSome? (fun j => (perform j s).map (j,·)) with
  | none => simp
  | some a => rcases a with ⟨k,u⟩; simp

theorem selected_unique {s t u : State} {k j : Kind}
    (h : fireSelected s k priority = some t)
    (e : fireSelected s j priority = some u) : k = j ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((selected_entry.mp h).symm.trans (selected_entry.mp e)))

theorem replay_step (s t : State) (k : Kind) (n : Nat) (ks : Actions) :
    replay ((k,n) :: ks) s = some t ↔
    ∃ u, fireSelected s k priority = some u ∧
      s.rest.length = n + u.rest.length ∧ replay ks u = some t := by
  simp [replay,Option.bind_eq_some,guard]

theorem replay_nil (s t : State) :
    replay [] s = some t ↔ s.rest = [] ∧ s = t := by
  simp [replay]

theorem replay_exists {s t : State} (d : Derives s t) :
    ∃ a, replay a s = some t := by
  induction d with
  | done h => exact ⟨[],(replay_nil _ _).mpr ⟨h,rfl⟩⟩
  | @step s u t h _ ih =>
    obtain ⟨k,hk⟩ := (first_iff_selected s u).mp h
    obtain ⟨ks,he⟩ := ih
    have len := (step_progress (first_iff.mp h)).2
    exact ⟨(k,s.rest.length - u.rest.length) :: ks,
      (replay_step ..).mpr ⟨u,hk,by omega,he⟩⟩

private theorem selected_progress {s t : State} {k : Kind}
    (ok : fireSelected s k priority = some t) : t.rest.length < s.rest.length :=
  (step_progress (first_iff.mp ((first_iff_selected s t).mpr ⟨k,ok⟩))).2

theorem replay_unique {s t u : State} {a b : Actions}
    (h : replay a s = some t) (e : replay b s = some u) : a = b ∧ t = u := by
  induction a generalizing s b with
  | nil =>
    obtain ⟨empty,rfl⟩ := (replay_nil _ _).mp h
    cases b with
    | nil => exact ⟨rfl,((replay_nil _ _).mp e).2⟩
    | cons b bs =>
      obtain ⟨k,n⟩ := b
      obtain ⟨v,ok,_⟩ := (replay_step ..).mp e
      have bad := selected_progress ok
      simp [empty] at bad
  | cons a as ih =>
    obtain ⟨k,n⟩ := a
    obtain ⟨v,ok,len,ha⟩ := (replay_step ..).mp h
    cases b with
    | nil =>
      have bad := selected_progress ok
      simp [((replay_nil _ _).mp e).1] at bad
    | cons b bs =>
      obtain ⟨j,m⟩ := b
      obtain ⟨v',ok',len',hb⟩ := (replay_step ..).mp e
      obtain ⟨rfl,rfl⟩ := selected_unique ok ok'
      obtain ⟨rfl,rfl⟩ := ih ha hb
      have hn : n = m := by omega
      subst m
      exact ⟨rfl,rfl⟩

theorem replay_total (s : State) :
    ∃ a, replay a s = some (scan s.rest.length s) ∧
      ∀ b u, replay b s = some u → b = a ∧ u = scan s.rest.length s := by
  obtain ⟨a,h⟩ := replay_exists (scan_derives (s := s) (Nat.le_refl _))
  exact ⟨a,h, fun _ _ e => replay_unique e h⟩


end CM.Whole.Priority
