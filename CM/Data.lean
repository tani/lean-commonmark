import CM.Base
import CM.Tables

/-! Lexical character classes (§2.1), backslashes (§2.4) and references (§2.5).
All tables are pure Lean values. `scripts/tables.py` records their provenance. -/
namespace CM

private def makeSet (s : String) : Std.HashSet Nat := Id.run do
  let mut set : Std.HashSet Nat := {}
  for range in s.splitOn " " do
    if let [lo, hi] := range.splitOn ":" then
      for n in [lo.toNat! : hi.toNat! + 1] do
        set := set.insert n
  return set

private def makeMap {α : Type} [BEq α] [Hashable α] (key : String → α)
    (s : String) : Std.HashMap α String := Id.run do
  let mut m : Std.HashMap α String := {}
  for row in s.splitOn " " do
    if let [k, v] := row.splitOn ":" then
      let value := String.mk ((v.splitOn ",").map (fun n => Char.ofNat n.toNat!))
      m := m.insert (key k) value
  return m

private def zsSet := makeSet Tables.zs
private def psSet := makeSet Tables.ps
private def foldMap := makeMap String.toNat! Tables.folds
private def nameMap := makeMap id Tables.names

def unicodeSpace (c : Char) : Bool :=
  if c.toNat < 128 then c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12
  else zsSet.contains c.toNat

def unicodePunct (c : Char) : Bool :=
  if c.toNat < 128 then asciiPunct c else psSet.contains c.toNat

/-- Full default Unicode case folding, including one-to-many mappings. -/
def caseFold (s : String) : String :=
  s.foldl (fun out c =>
    if c.toNat < 128 then out.push c.toLower
    else match foldMap.get? c.toNat with
      | some v => out ++ v
      | none => out.push c) ""

private def scalar (n : Nat) : Char :=
  if n == 0 || (0xD800 ≤ n && n ≤ 0xDFFF) || 0x10FFFF < n then '�' else Char.ofNat n

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 16

private def numeral (base bound : Nat) (xs : Chars) : Option (String × Nat) := do
  let ds := (xs.take bound).takeWhile (fun c => digit c < base)
  guard (!ds.isEmpty)
  guard (xs[ds.length]? == some ';')
  let n := ds.foldl (fun acc d => acc * base + digit d) 0
  return (String.singleton (scalar n), ds.length + 1)

/-- Rules following an ampersand. The second attribute counts the characters
    from just after the ampersand through the mandatory semicolon. -/
def entityRules : List (Rule Chars (String × Nat)) := [
  rule "Hexadecimal character reference" (fun
    | '#' :: 'x' :: xs | '#' :: 'X' :: xs => do
      let (v, n) ← numeral 16 6 xs
      return (v, n + 2)
    | _ => none),
  rule "Decimal character reference" (fun
    | '#' :: xs => do
      let (v, n) ← numeral 10 7 xs
      return (v, n + 1)
    | _ => none),
  rule "Named character reference" (fun xs => do
    let name := (xs.take Tables.maxName).takeWhile Char.isAlphanum
    guard (xs[name.length]? == some ';')
    return (← nameMap.get? (String.mk name), name.length + 1))
]

def entity : Chars → Option (String × Chars)
  | '&' :: xs => (fun (v,n) => (v, xs.drop n)) <$> derive entityRules xs
  | _ => none

/-- The remainder of a successful character reference is a proper suffix. -/
theorem entity_progress {xs rest : Chars} {v : String}
    (h : entity xs = some (v, rest)) : rest <:+ xs ∧ rest.length < xs.length := by
  unfold entity at h
  split at h
  · rename_i ys
    obtain ⟨⟨s, n⟩, _, he⟩ := Option.map_eq_some.mp h
    cases he
    exact ⟨(List.drop_suffix n ys).trans (List.suffix_cons '&' ys),
           Nat.lt_succ_of_le (List.drop_suffix n ys).length_le⟩
  · contradiction

/-- Decoded output is literal: an escaped ampersand cannot introduce a
    new reference. `entity_progress` justifies recursion on the suffix. -/
private def decode (xs : Chars) (out : String) : String :=
  match xs with
  | [] => out
  | '\\' :: d :: rest =>
    if asciiPunct d then decode rest (out.push d)
    else decode (d :: rest) (out.push '\\')
  | '&' :: cs =>
    match _h : entity ('&' :: cs) with
    | some (value, rest) => decode rest (out ++ value)
    | none => decode cs (out.push '&')
  | c :: cs => decode cs (out.push c)
termination_by xs.length
decreasing_by
  all_goals first | exact (entity_progress _h).2 | simp <;> omega

def unescape (s : String) : String := decode s.toList ""

@[simp] theorem unescape_empty : unescape "" = "" := by
  change decode [] "" = _
  rw [decode]


/-- Ordinary text survives the backslash and character-reference pass. -/
theorem unescape_literal (xs : Chars) (hslash : '\\' ∉ xs) (hamp : '&' ∉ xs) :
    unescape (String.mk xs) = String.mk xs := by
  suffices h : ∀ out : String, decode xs out = String.mk (out.toList ++ xs) from h ""
  induction xs with
  | nil => intro out; rw [decode]; cases out; simp
  | cons c xs ih =>
    intro out
    simp only [List.mem_cons, not_or] at hslash hamp
    rw [decode]
    rw [ih hslash.2 hamp.2]
    change String.mk ((out.toList ++ [c]) ++ xs) = _
    simp
    · exact fun _ _ h _ => hslash.1 h.symm
    · exact fun h => hamp.1 h.symm

end CM
