import CM.ResolveProof
import CM.Judgment

/-!
# The attributed document judgment

Selection, well-formed indexed derivation, and semantic evaluation are
separate premises. The checked derivation need not be unique under the
bare Aho semantics. The judgment, including ordered selection, is functional.
-/
namespace CM.PageIG

def Branch (refs : Refs) (depth : Nat) (b : Block) (t : Tree) : Prop :=
  ∃ steps, resolve refs depth b = some (t,steps)

inductive Derives (s : String) (doc : Document) : Prop where
  | document {p : Cert} {bs : List Block} {refs : Refs}
      (chosen : p = certificate (source s))
      (valid : grammar.check p (tape (source s)) = true)
      (inherited : replay (source s) (events p) = some (bs,refs))
      (children : Each (Branch refs (s.length + 2)) bs doc) : Derives s doc

private theorem branches_iff {refs : Refs} {depth : Nat} (bs : List Block) (ts : Document) :
    Each (Branch refs depth) bs ts ↔
    ∃ pairs, bs.mapM (resolve refs depth) = some pairs ∧ (gather pairs).1 = ts := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],rfl,rfl⟩
    | @cons b t bs ts hd _ ih =>
      obtain ⟨n,ok⟩ := hd
      obtain ⟨tail,success,eq⟩ := ih
      refine ⟨(t,n) :: tail, ?_, ?_⟩
      · rw [List.mapM_cons,ok]
        simp [success]
      · rw [← eq]; rfl
  · rintro ⟨pairs,h,rfl⟩
    induction bs generalizing pairs with
    | nil =>
      obtain rfl := Option.some.inj h
      exact .nil
    | cons b bs ih =>
      rw [List.mapM_cons] at h
      obtain ⟨⟨t,n⟩,step,h⟩ := Option.bind_eq_some.mp h
      obtain ⟨tail,steps,h⟩ := Option.bind_eq_some.mp h
      obtain rfl := Option.some.inj h
      exact .cons ⟨n,step⟩ (ih tail steps)

theorem derives_iff (s : String) (doc : Document) :
    Derives s doc ↔ parse s = some doc := by
  constructor
  · rintro ⟨p,valid,act,kids⟩
    subst_vars
    obtain ⟨pairs,ok,eq⟩ := (branches_iff _ _).mp kids
    have accepted := act
    simp [parse, analyze, execute, guard, valid, accepted, ok, eq]
  · intro h
    unfold parse at h
    cases ha : analyze s with
    | none => simp [ha] at h
    | some out =>
      simp [ha] at h
      subst doc
      obtain ⟨⟨bs,refs⟩,ex,ha⟩ := Option.bind_eq_some.mp ha
      obtain ⟨pairs,steps,ha⟩ := Option.bind_eq_some.mp ha
      obtain rfl := Option.some.inj ha
      refine .document rfl ?_ (execute_sound ex).2 ((branches_iff _ _).mpr ⟨pairs,steps,rfl⟩)
      obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp ex
      obtain ⟨_,v,_⟩ := Option.bind_eq_some.mp h
      simpa [guard] using v

theorem functional {s : String} {d e : Document} (x : Derives s d) (y : Derives s e) : d = e :=
  Option.some.inj (((derives_iff s d).mp x).symm.trans ((derives_iff s e).mp y))

/-- Whenever successful, return a document with both the attributed judgment
and a proof of membership of its block tape in the finite indexed grammar. -/
def certified (s : String) :
    Option {d : Document // Derives s d ∧ grammar.Generates (tape (source s))} :=
  match h : parse s with
  | some d => some ⟨d,(derives_iff s d).mpr h,parse_sound h⟩
  | none => none

end CM.PageIG
