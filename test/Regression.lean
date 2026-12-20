import CM
open CM

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
  -- Constructors and inherited attributes are checked before rendering.
  let ref : Target := ⟨"/first", ""⟩
  let src := "> [Straße]\r\n\r\n[STRASSE]: /first\r[strasse]: /last\r"
  check ((certified src).val == [.quote [.para [.link ref [.text "Straße"]]]]) "first definition"
  check (parse "" == []) "empty input"
  check (parse "a\x00b" == [.para [.text "a�b"]]) "NUL"
  check (parse "~~~x\n*a*\n~~~~" == [.code "x" "*a*\n"]) "literal"
  check (parse "- x\n- y\n" == [.list none true [[.para [.text "x"]], [.para [.text "y"]]]]) "tight"
  check (parse "- x\n\n- y" == [.list none false [[.para [.text "x"]], [.para [.text "y"]]]]) "loose"
  check (parse "***λ***" == [.para [.emph [.strong [.text "λ"]]]]) "emphasis"
  check (toHtml "~~~language-lean\n#check Nat" ==
    "<pre><code class=\"language-lean\">#check Nat\n</code></pre>\n") "class prefix"
  check (toHtml "[a][ ]\n\n[a]: /u" == "<p><a href=\"/u\">a</a>[ ]</p>\n") "blank label"
  check (toHtml "[x](a(b(c)d)e)" == "<p><a href=\"a(b(c)d)e\">x</a></p>\n") "balanced"
  for n in [3:18] do
    for m in [:20] do
      for k in [:20] do
        let doc := Language.document.run (String.mk (sample n m k))
        let some (.code _ body) := doc.head? | throw (IO.userError "missing code")
        check ((body.toList.count '\n' == 1) == (m < n && n ≤ k)) s!"fences {n} {m} {k}"
  IO.println "10 regressions and 6000 fence triples passed"
