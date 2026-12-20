import CM

open CM
def sampleWord := "+ + ~~~\n    x\n    y\n"

#eval (PageIG.parse sampleWord).map Html.render
#eval (NestedIG.literal.search 14 sampleWord.toList).isSome
#eval (NestedIG.literal.search 13 sampleWord.toList).isSome
#eval (MultiIG.parse "~~~~\n~~~\nx\n".toList).isSome
#eval (MultiIG.parse "~~~\n~~~\nx\n".toList).isSome
#check IG.Grammar.check_iff
#check IG.Grammar.search_bounded_iff
#check Nested.separation
#check Multi.separation
#check PageIG.certified
