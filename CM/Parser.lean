import CM.Block
import CM.Inline
import CM.Html

namespace CM

def parse (src : String) : Document :=
  let (forest, refs) := blocks (normalize src)
  forest.map (resolveBlock (inlines refs))

def toHtml (src : String) : String := Html.render (parse src)

end CM
