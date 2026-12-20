import CM.Base

/-! A local observation of resolved inlines. A literal singleton delimiter
or a link/image anywhere in the tree rejects it. -/
namespace CM.Surface.Machine

mutual
  def safe : CM.Inline → Bool
    | .text s => !(s == "*" || s == "_")
    | .emph xs | .strong xs => safeList xs
    | .link .. | .image .. => false
    | _ => true

  def safeList : List CM.Inline → Bool
    | [] => true
    | v :: vs => safe v && safeList vs
end

end CM.Surface.Machine
