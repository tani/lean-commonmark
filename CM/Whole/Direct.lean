import CM.Whole.Dyck

/-! A definition followed by two explicit, angle-bracketed destinations.
The three runs of parentheses are initially completely independent. -/
namespace CM.Whole.Direct

def after (w : Chars) : Chars := "(<p".toList ++ w ++ ">)".toList

def uses (u v : Chars) : String :=
  String.mk ("[x]".toList ++ after u ++ "[x]".toList ++ after v)

def source (w u v : Chars) : String :=
  String.mk (definition w ++ '\n' :: '\n' :: (uses u v).toList)

end CM.Whole.Direct
