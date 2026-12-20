import CM.Sync.Choices.FenceTree
import CM.Surface.Annotation

/-!
# Physical ownership of both tilde runs

The code block owns both complete lines whether or not the final run
closes it. Hence the position track alone does not decide the payload.
All offsets are in source scalars.
-/
namespace CM.Sync.Choices
open BlockGrammar Surface.Physical

private abbrev Acc := MProd (Array Nat) (MProd Bool Nat)

private theorem scan_ticks (n : Nat) (rest : Chars) (bounds : Array Nat) (p : Nat)
    (step : Char → Acc → Id (ForInStep Acc))
    (h : ∀ b i, step '~' ⟨b,false,i⟩ = .yield ⟨b,false,i+1⟩) :
    forIn (ticks n ++ rest) ⟨bounds,false,p⟩ step =
      forIn rest ⟨bounds,false,p+n⟩ step := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [show ticks (n+1) = '~' :: ticks n by simp [ticks,List.replicate_succ]]
    simp only [List.cons_append,List.forIn_cons,Id.bind_eq,h]
    rw [ih,show p+1+n = p+(n+1) by omega]

private theorem scan_last (n : Nat) (bounds : Array Nat) (p : Nat)
    (step : Char → Acc → Id (ForInStep Acc))
    (h : ∀ b i, step '~' ⟨b,false,i⟩ = .yield ⟨b,false,i+1⟩) :
    forIn (ticks n) ⟨bounds,false,p⟩ step = ⟨bounds,false,p+n⟩ := by
  simpa only [List.append_nil,List.forIn_nil,Id.pure_eq] using scan_ticks n [] bounds p step h

private theorem file_pair (n m : Nat) (hm : 0 < m) :
    index (String.mk (ticks n ++ ['\n'] ++ ticks m)) =
      ⟨#[ticks n,ticks m],#[0,n+1,n+1+m]⟩ := by
  simp only [index,fence_input n m hm]
  simp only [show ∀ cs : Chars, (String.mk cs).toList = cs from
    fun _ => rfl,List.append_assoc,List.cons_append,List.nil_append]
  rw [scan_ticks n _ _ _ _ (by intro b i; rfl)]
  simp only [List.forIn_cons,Id.bind_eq,Id.pure_eq,Nat.zero_add,beq_self_eq_true,
    Bool.and_false,Bool.true_or,Bool.false_eq_true,↓reduceIte,
    show ('\n' == '\r') = false from rfl]
  rw [scan_last m _ _ _ (by intro b i; rfl)]
  rfl

theorem fence_positions (n m : Nat) (hn : 3 ≤ n) (hm : 0 < m) (d : Surface.Document) :
    Surface.positions (String.mk (ticks n ++ ['\n'] ++ ticks m)) d =
      ([],[⟨.codeBlock,0,n+1+m⟩]) := by
  have v : root.current #[ticks n,ticks m] 0 = ⟨fLine n, none⟩ := by rfl
  have e := dispatch_pair n m hn
  unfold root at v e
  simp only [Surface.positions,Surface.blockSpans,file_pair n m hm,walk,
    Std.Range.forIn_eq_forIn_range',
    show #[ticks n,ticks m].size = 2 from rfl,
    show List.range' 0 ([0:2] : Std.Range).size 1 = [0,1] by decide,
    List.forIn_cons,Id.bind_eq,Id.pure_eq,e,v,fence_opens n hn]
  cases n with
  | zero => contradiction
  | succ n => rfl

end CM.Sync.Choices
