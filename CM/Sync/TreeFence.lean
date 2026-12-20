import CM.Sync.Tree
import CM.Surface.FenceTree

namespace CM.Sync.TreeCodec
open Surface.FenceIG

theorem code_length (info body : String) :
    (encode ⟨[],[.code info body]⟩).length = info.toList.length + body.toList.length + 7 := by
  simp [encode,definitions,blocks,block,string]
  omega

/-- Every sole-code witness in the unbounded regular fence family needs
at most two syntax symbols per source position. -/
theorem short_fence (n : Nat) (ms : List Nat) (hn : 3 ≤ n) (h : ∀ m ∈ ms, m < n) :
    (encode (Surface.parse (String.mk (Multi.source n ms)))).length ≤
      2 * (Multi.source n ms).length := by
  have ht : "".trim = "" := by
    simp (config := {decide := true}) [String.trim,String.toSubstring,Substring.trim,
      Substring.takeWhileAux,Substring.takeRightWhileAux,Substring.toString,String.extract]
  rw [parse_eq n ms hn h,code_length,show (fHeader n).info.toList = [] by simp [fHeader,ht]]
  simp only [Multi.source,content,show ∀ cs : List Char, (String.mk cs).toList = cs from fun _ => rfl,List.length_cons,List.length_append,List.length_nil,
    ticks,List.length_replicate]
  omega

end CM.Sync.TreeCodec
