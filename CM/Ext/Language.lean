import CM.Ext.Guard
import CM.Ext.Probe
import CM.Ext.Class
import CM.Ext.Hom

/-!
# The target of elimination

The quantifier order matters. One finite production list must work for
every input, including negative instances. No bound on derivations is used.
-/
namespace CM.IG

abbrev Lang (T : Type) := List T → Prop

def Indexed {T : Type} (L : Lang T) : Prop :=
  ∃ (N F : Type) (g : Grammar N F T), ∀ w, g.Generates w ↔ L w

variable {T A X R N F : Type}

/-- A finite family can share a single state even if the individual
state types differ. Only the listed keys matter. -/
theorem Probe.family (keys : List R) (read : R → Probe T Bool) :
    ∃ p : Probe T (R → Bool), ∀ r ∈ keys, ∀ w, p.run w r = (read r).run w := by
  classical
  induction keys with
  | nil => exact ⟨const (fun _ => false), by simp⟩
  | cons k ks ih =>
    obtain ⟨p,h⟩ := ih
    refine ⟨((read k).zip p).map fun s r => if r = k then s.1 else s.2 r, ?_⟩
    intro r hr w
    change (if r = k then (read k).run w else p.run w r) = _
    split
    · subst r; rfl
    · exact h r ((List.mem_cons.mp hr).resolve_left (by assumption)) w

/-- Independently typed regular tests at each production. The predicate
is evaluated in its full right context, including following siblings. -/
theorem Guard.indexed (g : Grammar N F T) (tests : Rule N F T → Probe T Bool) :
    Indexed (Guard.Generates g fun r => (tests r).run) := by
  obtain ⟨p,h⟩ := Probe.family g.rules tests
  obtain ⟨Q,m,f,k⟩ := p.finite
  let allow : Look.Guard N F T Q := fun r q => f q r
  exact ⟨_,_,Look.compile g m allow,
    Guard.compile_iff_of_mem g m _ allow (fun r hr z => by
      unfold allow; rw [k,h r hr])⟩

/-- Ordinary IG languages are included without a change of semantics. -/
theorem Indexed.base (g : Grammar N F T) : Indexed g.Generates :=
  ⟨N,F,g,fun _ => Iff.rfl⟩

variable {L : Lang T}

theorem Indexed.filter (h : Indexed L) (p : Probe T Bool) :
    Indexed (fun w => L w ∧ p.run w = true) := by
  obtain ⟨_,_,g,hg⟩ := h
  obtain ⟨_,m,f,k⟩ := p.finite
  exact ⟨_,_,Look.intersect g m f, fun w => by rw [Look.intersect_iff,hg,k]⟩

theorem Indexed.preimage (h : Indexed L) (d : PEG.Finite.Domain A) (token : A → T) :
    Indexed (fun w => L (w.map token)) := by
  classical
  obtain ⟨_,_,g,hg⟩ := h
  exact ⟨_,_,Classes.compile g d.values token,
    fun w => (Classes.compile_iff g d.values token d.all w).trans (hg _)⟩

theorem Indexed.emit (h : Indexed L) (out : T → List A) :
    Indexed (fun w => ∃ u, L u ∧ u.flatMap out = w) := by
  obtain ⟨_,_,g,hg⟩ := h
  exact ⟨_,_,Hom.compile g out, fun w => by simp only [Hom.compile_iff,hg]⟩

/-- A committed family may use an unbounded key type. Its finite list of
alternatives bounds the observable results. Ties are broken by source order. -/
theorem Guard.priority {K : Type} (g : Grammar N F T)
    (arms : List (K × Probe T Bool)) (key : Rule N F T → Option K) [DecidableEq K] :
    Indexed (Guard.Generates g fun r xs => match key r with
      | none => true
      | some k => decide ((Probe.first arms).run xs = some k)) := by
  let p := Probe.first arms
  let tests := fun r => match key r with
    | none => (Probe.const true : Probe T Bool)
    | some k => p.map fun answer => decide (answer = some k)
  have he : (fun r => (tests r).run) = (fun r xs => match key r with
      | none => true | some k => decide (p.run xs = some k)) := by
    funext r xs
    unfold tests
    cases key r <;> rfl
  have h := Guard.indexed g tests
  rw [he] at h
  exact h

end CM.IG
