import CM.Surface.Machine

/-! Each escape emits a punctuation character and fixes the left
context of the next operation. In particular text never absorbs the
first character of the following operation. -/
namespace CM.Surface.Machine

def token : Op → Chars
  | .push false => "*a\\.".toList
  | .push true => "_a\\.".toList
  | .pop false => "a*\\.".toList
  | .pop true => "a_\\.".toList
  | .inc => "[\\.".toList
  | .dec => "]\\.".toList
  | .zero => "](p)\\.".toList

def program (w : List Op) : Chars := ['\\','.'] ++ w.flatMap token ++ ['z']

end CM.Surface.Machine
