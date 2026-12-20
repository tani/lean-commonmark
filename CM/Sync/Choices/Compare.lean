import CM.Fence
import CM.Ext.Language

/-!
# Two-line tilde fences

The two starts of a context-free grammar compare widths by removing one
tilde from both ends. For a closer, the recursion bottoms out at opening
width three. For a shorter second run, it stops when the second width is
one or the minimum pair (three, two) has been reached.
-/
namespace CM.Sync.Choices

def closed (xs : Chars) : Prop :=
  ∃ n m : Nat, 3 ≤ n ∧ n ≤ m ∧ xs = ticks n ++ ['\n'] ++ ticks m

def shorter (xs : Chars) : Prop :=
  ∃ n m : Nat, 3 ≤ n ∧ 0 < m ∧ m < n ∧ xs = ticks n ++ ['\n'] ++ ticks m

namespace Compare
open IG

inductive Name where
  | close | short | extra
  deriving DecidableEq, Repr

def grammar (start : Name) : Grammar Name Unit Char where
  start := start
  rules := [
    .copy .close [.inr '~', .inl .close, .inr '~'],
    .copy .close [.inr '~', .inr '~', .inr '~', .inr '\n', .inr '~', .inr '~', .inr '~', .inl .extra],
    .copy .short [.inr '~', .inl .short, .inr '~'],
    .copy .short [.inr '~', .inr '~', .inr '~', .inl .extra, .inr '\n', .inr '~'],
    .copy .short [.inr '~', .inr '~', .inr '~', .inr '\n', .inr '~', .inr '~'],
    .copy .extra [.inr '~', .inl .extra],
    .copy .extra [] ]

private def pair (n m : Nat) := ticks n ++ ['\n'] ++ ticks m

private theorem grow (n m : Nat) :
    pair (n+1) (m+1) = '~' :: (pair n m ++ ['~']) := by
  unfold pair ticks
  rw [List.replicate_succ (n := n),List.replicate_succ' (n := m)]
  simp

private def means : Name → Chars → Prop
  | .close, w => closed w
  | .short, w => shorter w
  | .extra, w => ∃ n, w = ticks n

private def sequence : Form Name Char → Chars → Prop
  | [], w => w = []
  | .inr c :: rhs, w => ∃ v, w = c :: v ∧ sequence rhs v
  | .inl x :: rhs, w => ∃ u v, w = u ++ v ∧ means x u ∧ sequence rhs v

private theorem rule_sound {s x rhs w}
    (m : IG.Rule.copy x rhs ∈ (grammar s).rules) (h : sequence rhs w) : means x w := by
  simp [grammar] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp only [sequence,means,closed,shorter] at h
  · obtain ⟨_,rfl,_,_,rfl,⟨n,m,hn,hm,rfl⟩,_,rfl,rfl⟩ := h
    exact ⟨n+1,m+1,by omega,by omega,(grow _ _).symm⟩
  · obtain ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,_,rfl,⟨k,rfl⟩,rfl⟩ := h
    exact ⟨3,k+3,by decide,by omega,by simp [ticks,List.replicate_succ]⟩
  · obtain ⟨_,rfl,_,_,rfl,⟨n,m,hn,hm,lt,rfl⟩,_,rfl,rfl⟩ := h
    exact ⟨n+1,m+1,by omega,by omega,by omega,(grow _ _).symm⟩
  · obtain ⟨_,rfl,_,rfl,_,rfl,_,_,rfl,⟨k,rfl⟩,_,rfl,_,rfl,rfl⟩ := h
    exact ⟨k+3,1,by omega,by decide,by omega,by simp [ticks,List.replicate_succ]⟩
  · obtain ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,rfl⟩ := h
    exact ⟨3,2,by decide,by decide,by decide,rfl⟩
  · obtain ⟨_,rfl,_,_,rfl,⟨k,rfl⟩,rfl⟩ := h
    exact ⟨k+1,by simp [ticks,List.replicate_succ]⟩
  · exact ⟨0,h⟩

private theorem sound {s w} (h : (grammar s).Generates w) : means s w := by
  refine Grammar.Derives.rec
    (motive_1 := fun x _ w _ => means x w)
    (motive_2 := fun _ rhs w _ => sequence rhs w)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ m _ ih; exact rule_sound m ih
  · intro _ _ _ _ _ m; simp [grammar] at m
  · intro _ _ _ _ _ m; simp [grammar] at m
  · intro; rfl
  · intro _ _ _ _ _ ih; exact ⟨_,rfl,ih⟩
  · intro _ _ _ _ _ _ _ l r; exact ⟨_,_,rfl,l,r⟩

private theorem extra (s k) : (grammar s).Derives .extra [] (ticks k) := by
  induction k with
  | zero => exact .copy (rhs := []) (by simp [grammar]) .nil
  | succ k ih =>
    rw [ticks,List.replicate_succ,← List.append_nil (List.replicate k '~')]
    exact .copy (rhs := [.inr '~',.inl .extra]) (by simp [grammar]) (.terminal (.child ih .nil))

private theorem close (n m : Nat) (le : n ≤ m) :
    (grammar .close).Derives .close [] (pair (n+3) (m+3)) := by
  induction n generalizing m with
  | zero =>
    have e : pair 3 (m+3) = '~' :: '~' :: '~' :: '\n' :: '~' :: '~' :: '~' :: (ticks m ++ []) := by
      simp [pair,ticks,List.replicate_succ]
    rw [e]
    exact .copy (rhs := [.inr '~',.inr '~',.inr '~',.inr '\n',.inr '~',.inr '~',.inr '~',.inl .extra])
      (by simp [grammar]) (.terminal (.terminal (.terminal (.terminal
        (.terminal (.terminal (.terminal (.child (extra _ _) .nil))))))))
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [grow]
      exact .copy (rhs := [.inr '~',.inl .close,.inr '~']) (by simp [grammar])
        (.terminal (.child (ih m (by omega)) (.terminal .nil)))

private theorem short (n m : Nat) (lt : m+1 < n+3) :
    (grammar .short).Derives .short [] (pair (n+3) (m+1)) := by
  induction m generalizing n with
  | zero =>
    have e : pair (n+3) 1 = '~' :: '~' :: '~' :: (ticks n ++ ['\n','~']) := by
      simp [pair,ticks,List.replicate_succ]
    rw [e]
    exact .copy (rhs := [.inr '~',.inr '~',.inr '~',.inl .extra,.inr '\n',.inr '~'])
      (by simp [grammar]) (.terminal (.terminal (.terminal
        (.child (extra _ _) (.terminal (.terminal .nil))))))
  | succ m ih =>
    cases n with
    | zero =>
      have hm : m = 0 := by omega
      subst m
      exact .copy (rhs := [.inr '~',.inr '~',.inr '~',.inr '\n',.inr '~',.inr '~'])
        (by simp [grammar]) (.terminal (.terminal (.terminal
          (.terminal (.terminal (.terminal .nil))))))
    | succ n =>
      rw [grow]
      exact .copy (rhs := [.inr '~',.inl .short,.inr '~']) (by simp [grammar])
        (.terminal (.child (ih n (by omega)) (.terminal .nil)))

theorem closed_iff (w : Chars) : (grammar .close).Generates w ↔ closed w := by
  refine ⟨sound,?_⟩
  rintro ⟨n,m,hn,le,rfl⟩
  exact show (grammar .close).Generates (pair n m) from by
    rw [show n = (n-3)+3 by omega,show m = (m-3)+3 by omega]
    exact close _ _ (by omega)

theorem shorter_iff (w : Chars) : (grammar .short).Generates w ↔ shorter w := by
  refine ⟨sound,?_⟩
  rintro ⟨n,m,hn,hm,lt,rfl⟩
  exact show (grammar .short).Generates (pair n m) from by
    rw [show n = (n-3)+3 by omega,show m = (m-1)+1 by omega]
    exact short _ _ (by omega)

end Compare

theorem closed_indexed : IG.Indexed closed :=
  ⟨_,_,Compare.grammar .close,Compare.closed_iff⟩

theorem shorter_indexed : IG.Indexed shorter :=
  ⟨_,_,Compare.grammar .short,Compare.shorter_iff⟩

end CM.Sync.Choices
