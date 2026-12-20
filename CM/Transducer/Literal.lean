import CM.Transducer.Output
import CM.Meet.Binary

/-!
# Unbounded binary literals with finite-state control

Opening tildes consume input silently, LF writes the header, each body
letter writes one glyph, and a final epsilon action closes the tree.
The grammar places no bound on the number of alternations.
-/
namespace CM.Transducer.Literal
open IG Meet.Binary Sync.TreeCodec

abbrev Act := Option Char

def write : Act → Tape
  | none => [.glyph '\n',.tag .stop,.edge (false,.codeBlock),.tag .treesEnd]
  | some '~' => []
  | some '\n' => [.tag .doc,.edge (true,.codeBlock),.tag .code,.tag .stop]
  | some c => [.glyph c]

def ports : Ports Act Symbol := ⟨id,write⟩
def trace (xs : Chars) : List Act := xs.map some ++ [none]

private def bit : PEG.Finite.Domain Bool := ⟨[false,true],by intro x; cases x <;> decide⟩

private def ends : Probe Act Bool :=
  let d := bit.prod bit
  Probe.dfa ⟨d.values,d.all,fun a s => (false, if a.isNone then s.1 else s.2),
    (true,false)⟩ Prod.snd

private theorem ends_iff (z : List Act) :
    ends.run z = true ↔ z = trace (z.filterMap id) := by
  induction z with
  | nil => decide
  | cons a z ih =>
    cases a with
    | none =>
      cases z with
      | nil => decide
      | cons b z =>
        change false = true ↔ none :: b :: z = trace ((b :: z).filterMap id)
        cases (b :: z).filterMap id <;> simp [trace]
    | some c =>
      change ends.run z = true ↔ some c :: z = some c :: trace (z.filterMap id)
      simp [ih]

@[simp] theorem read_trace (xs : Chars) : (trace xs).filterMap id = xs := by
  simp [trace,List.filterMap_map,Function.comp_def]

-- Use the input projection itself for the finite-state source test.
private def rawProbe : Probe Act Bool :=
  ⟨fun z => rawTest.run (z.filterMap id),by
    obtain ⟨Q,m,f,h⟩ := rawTest.finite
    let d : Look.DFA Q Act := ⟨m.states,m.all,fun a q =>
      match a with | none => q | some c => m.step c q,m.eof⟩
    have aux (z : List Act) : d.run z = m.run (z.filterMap id) := by
      induction z with
      | nil => rfl
      | cons a z ih => rw [Look.DFA.run_cons,ih]; cases a <;> rfl
    exact ⟨Q,d,f,fun z => by rw [aux,h]⟩⟩

def check := ends.conj rawProbe
def domain (xs : Chars) := ∃ u, u ≠ [] ∧ binary u ∧ xs = raw u

theorem raw_exact (xs : Chars) : rawTest.run xs = true ↔ domain xs := by
  have e := raw_iff (Sync.annotate xs)
  unfold Meet.Binary.domain at e
  rwa [Sync.source_eq] at e

theorem check_iff (z : List Act) : check.run z = true ↔
    z = trace (z.filterMap id) ∧ domain (z.filterMap id) := by
  change (ends.run z && rawTest.run (z.filterMap id)) = true ↔ _
  rw [Bool.and_eq_true,ends_iff,raw_exact]

theorem written {u : Chars} (h : binary u) :
    (trace (raw u)).flatMap write = encode (doc u) := by
  have aux (xs : Chars) (b : binary xs) :
      (xs.map some).flatMap write = xs.map Symbol.glyph := by
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      have e := ih (fun a m => b a (List.mem_cons_of_mem _ m))
      rcases b c List.mem_cons_self with rfl|rfl <;>
        rw [List.map_cons,List.flatMap_cons,e] <;> rfl
  rw [encoded,trace,List.flatMap_append,raw,List.map_append,List.flatMap_append,aux u h,
    List.append_assoc]
  rfl

theorem exact (xs : Chars) (ys : Tape) :
    Runs ports (fun z => check.run z = true) xs ys ↔ domain xs ∧ Output xs ys := by
  rw [output_iff]
  constructor
  · rintro ⟨z,ok,rfl,rfl⟩
    obtain ⟨eq,d⟩ := (check_iff z).mp ok
    refine ⟨d,?_⟩
    obtain ⟨u,ne,h,e⟩ := d
    change encode (Surface.parse (String.mk (z.filterMap id))) = z.flatMap write
    rw [e,Meet.Binary.parse ne h,← written h,← e,← eq]
  · rintro ⟨⟨u,ne,h,rfl⟩,rfl⟩
    refine ⟨trace (raw u),(check_iff _).mpr ?_,read_trace _,?_⟩
    · rw [read_trace]; exact ⟨rfl,u,ne,h,rfl⟩
    · rw [Meet.Binary.parse ne h]; exact written h

theorem indexed :
    ∃ (N F : Type) (g : IndexedMachine N F Act Symbol),
      ∀ xs ys, g.Translates xs ys ↔ domain xs ∧ Output xs ys := by
  let chars : PEG.Finite.Domain Char := ⟨IG.Classes.chars,IG.Classes.mem_chars⟩
  obtain ⟨N,F,g,h⟩ := Indexed.regularTest chars.opt check
  refine ⟨N,F,⟨g,ports⟩,fun xs ys => ?_⟩
  have eq : g.Generates = fun z => check.run z = true := funext fun z => propext (h z)
  change Runs ports g.Generates xs ys ↔ _
  rw [eq,exact]

end CM.Transducer.Literal
