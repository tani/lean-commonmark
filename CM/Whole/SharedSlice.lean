import CM.Whole.Obstruction
import CM.Whole.Read

/-!
# Sharing the link target on the three-reference slice

In this protocol each of the three target fields stores a reference key.
The sole definition is already on the source track. The three copy-only
rules below form a context-free grammar within the Aho syntax.

The semantic retrieval step replaces keys with values *after* recognition.
The equivalence concerns exactly the source template and one-paragraph
filter from the triple-copy reduction. It does not extend to arbitrary
documents or to the word language after expansion.
-/
namespace CM.Whole.SharedSlice
open IG

def pointer : Target := ⟨"x",""⟩

def placeholders : Document :=
  [.para [.link pointer [.text "x"], .text " ",
          .link pointer [.text "x"], .text " ",
          .link pointer [.text "x"]]]

def packed (w : Chars) : Word := encode (candidate w) placeholders

/-- The same accepted source words as the resolved-graph restriction. -/
def shared (t : Word) : Prop :=
  ∃ xs, gate.run (encode xs (CM.parse (String.mk xs))) = true ∧ t = encode xs placeholders

theorem shared_iff (t : Word) : shared t ↔ ∃ w, DyckTree w ∧ t = packed w := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (visible.filter_iff xs).mp h
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨candidate w,(visible.filter_iff _).mpr ⟨w,hw,rfl⟩,rfl⟩

inductive NT where
  | start | body
  deriving DecidableEq, Repr

private def src (w : Chars) : Word := w.map Sum.inl
private def headWord : Word := src "[x]: p".toList
private def tailWord : Word := encode trailer placeholders
private def literals (w : Word) : Form NT Sym := w.map Sum.inr

/-- S → header D trailer, D → ε | '(' D ')' D. -/
def grammar : Grammar NT Unit Sym where
  start := .start
  rules := [
    .copy .start (literals headWord ++ .inl .body :: literals tailWord),
    .copy .body [],
    .copy .body [.inr (.inl '('),.inl .body,.inr (.inl ')'),.inl .body]
  ]

private theorem packed_eq (w : Chars) :
    packed w = headWord ++ (src w ++ tailWord) := by
  simp only [packed,candidate,definition,headWord,tailWord,src,encode,
    List.map_append,List.append_assoc]

private theorem body {w : Chars} (h : DyckTree w) : grammar.Derives .body [] (src w) := by
  induction h with
  | nil => exact .copy (rhs := []) (by simp [grammar]) .nil
  | node _ _ hu hv =>
    refine .copy (rhs := [.inr (.inl '('),.inl .body,.inr (.inl ')'),.inl .body])
      (by simp [grammar]) ?_
    simp only [src,List.map_cons,List.map_append]
    refine .terminal (.child hu (.terminal ?_))
    simpa only [List.append_nil] using Grammar.Expands.child hv .nil

private theorem before (a : Word) {rhs : Form NT Sym} {w : Word}
    (h : grammar.Expands [] rhs w) :
    grammar.Expands [] (literals a ++ rhs) (a ++ w) := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact .terminal ih

private theorem complete {w : Chars} (h : DyckTree w) : grammar.Generates (packed w) := by
  rw [packed_eq]
  refine .copy (rhs := literals headWord ++ .inl .body :: literals tailWord)
    (by simp [grammar]) (before _ (.child (body h) ?_))
  simpa only [List.append_nil] using before tailWord .nil

private def Meaning : NT → Word → Prop
  | .body,t => ∃ w, DyckTree w ∧ t = src w
  | .start,t => ∃ w, DyckTree w ∧ t = packed w

private inductive Read : Form NT Sym → Word → Prop where
  | nil : Read [] []
  | letter {c ts w} : Read ts w → Read (.inr c :: ts) (c :: w)
  | child {x ts u w} : Meaning x u → Read ts w → Read (.inl x :: ts) (u ++ w)

private theorem strip (a : Word) {ts : Form NT Sym} {w : Word}
    (h : Read (literals a ++ ts) w) : ∃ z, w = a ++ z ∧ Read ts z := by
  induction a generalizing w with
  | nil => exact ⟨w,rfl,h⟩
  | cons t a ih =>
    cases h with
    | letter h =>
      obtain ⟨z,rfl,hz⟩ := ih h
      exact ⟨z,rfl,hz⟩

private theorem sound {x s t} (h : grammar.Derives x s t) : Meaning x t := by
  refine Grammar.Derives.rec (motive_1 := fun n _ w _ => Meaning n w)
    (motive_2 := fun _ f w _ => Read f w) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro n rhs _ w mem _ ih
    simp only [grammar,List.mem_cons,List.not_mem_nil,or_false,Rule.copy.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨_,rfl,r⟩ := strip headWord ih
      cases r with
      | child h b =>
        obtain ⟨w,hw,rfl⟩ := h
        have k := strip tailWord (ts := []) (by simpa using b)
        obtain ⟨ws,e,r⟩ := k
        cases r
        exact ⟨w,hw,by rw [e,List.append_nil,packed_eq]⟩
    · cases ih
      exact ⟨[],.nil,rfl⟩
    · cases ih with
      | letter h =>
        cases h with
        | child hu h =>
          cases h with
          | letter h =>
            cases h with
            | child hv h =>
              cases h
              obtain ⟨u,a,rfl⟩ := hu
              obtain ⟨v,b,rfl⟩ := hv
              exact ⟨_,.node a b,by simp [src]⟩
  · intro _ _ _ _ _ mem; simp [grammar] at mem
  · intro _ _ _ _ _ mem; simp [grammar] at mem
  · exact @fun _ => .nil
  · exact @fun _ _ _ _ _ r => .letter r
  · exact @fun _ _ _ _ _ _ _ h r => .child h r

theorem generates_iff (t : Word) : grammar.Generates t ↔ shared t := by
  rw [shared_iff]
  constructor
  · exact fun h => sound h
  · rintro ⟨w,hw,rfl⟩; exact complete hw

theorem indexed : Indexed shared := ⟨_,_,grammar,generates_iff⟩

theorem packed_iff (w : Chars) : grammar.Generates (packed w) ↔ Dyck w := by
  rw [generates_iff,shared_iff,dyck_iff]
  constructor
  · rintro ⟨u,h,e⟩
    have eq := congrArg (List.filterMap sourceLetter) e
    simp only [packed,project,candidate,definition,List.append_cancel_right_eq,
      List.append_cancel_left_eq] at eq
    exact eq.symm ▸ h
  · exact fun h => ⟨w,h,rfl⟩

theorem copy_only :
    grammar.rules.length = 3 ∧ ∀ r ∈ grammar.rules, ∃ n rhs, r = .copy n rhs := by
  refine ⟨rfl,?_⟩
  intro r hr
  simp only [grammar,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩

/-- Read one field of this protocol. A link must name the defined key. -/
private def fill (key : String) (value : Target) : Inline → Option Inline
  | .link k xs =>
    if k.url == key && k.title.isEmpty then some (.link value xs) else none
  | .text s => some (.text s)
  | _ => none

/-- Retrieve the three links from their keys and the single source
definition. No document parser or IG membership oracle is consulted. -/
def restore (t : Word) : Option (Chars × Document) := do
  let (xs,[.para body]) ← decode t | none
  let (key,value,[]) ← refDef (xs.takeWhile (· != '\n')) | none
  let resolved ← body.mapM (fill key value)
  return (xs,[.para resolved])

private theorem firstLine (w : Chars) (hw : Parens w) :
    (candidate w).takeWhile (· != '\n') = definition w := by
  have h : (w ++ trailer).takeWhile (· != '\n') = w := by
    induction w with
    | nil => rfl
    | cons c cs ih =>
      have e : (c != '\n') = true := by rcases hw c (by simp) with rfl|rfl <;> rfl
      rw [List.cons_append,List.takeWhile_cons, if_pos e,ih (fun t ht => hw t (by simp [ht]))]
  let a := "[x]: p".toList
  change ((a ++ w) ++ trailer).takeWhile _ = a ++ w
  rw [List.append_assoc]
  exact congrArg (a ++ ·) h

theorem restore_packed (w : Chars) (h : DyckTree w) :
    restore (packed w) = some (candidate w,Triplicate.doc w) := by
  simp only [restore,packed,decode_encode,placeholders,Option.bind_eq_bind,Option.some_bind,
    firstLine w h.parens,refDef_eq w h.parens,if_pos h.dyck]
  rfl

/-- Retrieval is total on the generated language and yields the actual
resolved AST of the projected source. -/
theorem restore_exact (t : Word) (h : grammar.Generates t) :
    let xs := t.filterMap sourceLetter
    restore t = some (xs,CM.parse (String.mk xs)) := by
  obtain ⟨w,hw,rfl⟩ := (shared_iff t).mp ((generates_iff t).mp h)
  dsimp only
  rw [restore_packed w hw,packed,project]
  change _ = some (_,CM.parse (Triplicate.source w))
  rw [Triplicate.parse_yes w hw.parens hw.dyck]

/-- The image of the shared language after retrieval and re-encoding is
precisely the original regular restriction of the resolved graph. -/
theorem image_iff (z : Word) :
    (∃ t, grammar.Generates t ∧ (restore t).map (fun r => encode r.1 r.2) = some z) ↔
      language z ∧ gate.run z = true := by
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨xs,ok,rfl⟩ := (generates_iff t).mp h
    rw [restore_exact _ h,project] at e
    change some (encode xs (CM.parse (String.mk xs))) = some z at e
    cases Option.some.inj e
    exact ⟨⟨xs,rfl⟩,ok⟩
  · rintro ⟨⟨xs,rfl⟩,ok⟩
    have h := (generates_iff _).mpr ⟨xs,ok,rfl⟩
    exact ⟨_,h,by rw [restore_exact _ h,project]; rfl⟩

end CM.Whole.SharedSlice
