# 実行例と検証手順

コマンドはリポジトリ直下で実行する。

## 再現

Lean と付属の Lake 以外の Lean パッケージは不要。フル検査は Python 3 と SHA-256 コマンドも使う。比較用の C、JS 実装は公式試験に不要。

```sh
lake build
lake exe spec
sh scripts/check.sh
```

[型付き変換文法](TransducerDSL.md) の下位規則は `lake env lean scripts/show_transducer.lean` で確認できる。構文解析の比較測定は `lake exe transducer_bench` で行う。

[検査スクリプト](../scripts/check.sh) は同梱した公式 JSON の SHA-256、ビルド、652例、回帰試験、拡張の正負例、字句境界、全文書の符号化、2種類のコピーの帰着例、構文注釈と位置、19,608通りの操作列、同期注釈と直接復号、注釈の改変と二文字のコード本文、686宣言の依存公理、IG の正負例、AST の比較、インライン、実行ファイルを介した HTML 再検証を扱う。[前版のクリーンビルドの記録](../results/history/clean-build.txt) と [公理の一覧](../results/axioms.txt) を参照。例ごとの HTML のハッシュは [spec-details.jsonl](../results/spec-details.jsonl) にある。次のコマンドで同じ形式を出力できる。

```sh
python3 scripts/spec_details.py > my-results.jsonl
cmp my-results.jsonl results/spec-details.jsonl
```

`Test.lean` は全652件の連番と出力を検査する。HTML の生成には文書規則 `CM.Transducer.grammar` を使う。比較用に `CM.parse` と `PageIG.analyze` の木をそれぞれ照合する。`spec_details.py` は番号や期待値を渡さず、Markdown のみを `cm --jsonl` に送る。

## コマンドライン

`surface` は引数なしで JSON 配列を返す。各要素は原文の 1 文字または構文タグである。`--pretty` は目視用、`--tree` は解釈前の抽象構文木、`--html` は解釈後の HTML を出力する。`--jsonl` と `--html-jsonl` はそれぞれ注釈と HTML の一括処理用である。

```sh
printf '[x]: p(())\n\n[x] [x]' | .lake/build/bin/surface --pretty
printf '%s' '*a*' | .lake/build/bin/surface
```

`cm` の通常出力、`--jsonl`、`--ast`、`--syntax`、`--shared-syntax` はいずれも DSL で解析する。`--trace` と `--rules` は従来の IG、`--attr-trace` と `--attr-rules` は属性文法の研究用コマンドとして残してある。

```sh
printf '%s\n' '+ + ~~~' '    x' '    y' | .lake/build/bin/cm --ast
printf '%s\n' '~~~~' '~~~' 'x' | .lake/build/bin/cm --trace
printf '%s\n' '> *Check* [this][r]' '' '[r]: /url' | .lake/build/bin/cm
printf '[x]: p(())\n\n[x] [x] [x]' | .lake/build/bin/cm --syntax
printf '[x]: p(())\n\n[x](<p(())>)[x](<p(())>)' | .lake/build/bin/cm --shared-syntax
```

| オプション | 内容 |
|---|---|
| なし | 標準入力を HTML に変換する |
| `--ast` | 参照解決後の木を Lean の `Repr` 形式で出力する |
| `--syntax` | 原文と `CM.parse` の解決済み構文木を有限アルファベットの列として JSON 配列に出力する |
| `--shared-syntax` | 原文と、定義表の URL・タイトルを共有する構文木を JSON 配列に出力する |
| `--rules` | ブロックとインラインの有限 IG の全規則を出力する |
| `--trace` | 規則適用数、ブロックの終端列・導出証明書・イベント列、最終 AST を出力する |
| `--jsonl` | 行ごとに JSON 文字列を読み、HTML を JSON 文字列で返す |
| `--attr-trace`、`--attr-rules` | 比較対象である前版の属性文法を観察する |

出力は公式例に合わせて生 HTML を保持する。信頼できない入力をブラウザに表示するときは、表示側で HTML をサニタイズする。

## Lean からの実行例

```lean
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
```

このコードは [Examples.lean](../test/Examples.lean) で実行できる。探索と認識の例は順に `true`、`false`、`true`、`false` となる。汎用探索は規則数を上限にした深さ優先探索で、失敗はその上限内での結論である。公式試験の IG 比較では専用の探索と同じ IG 証明書検査器を使う。

## ソースの案内

| 対象 | ファイル |
|---|---|
| 有限交差の必要十分条件 | [Meet](../CM/Meet.lean)・[衝突の分離](../CM/Meet/Collision.lean)・[有限候補への帰着](../CM/Meet/Uniform.lean) |
| 同期注釈の正準性 | [Document](../CM/Sync/Document.lean)・[選択条件](../CM/Sync/Choices.lean)・[検証器](../CM/Sync/Choices/Check.lean) |
| 原文の構文注釈と射影 | [Surface](../CM/Surface.lean)・[Annotation](../CM/Surface/Annotation.lean)・[Outline](../CM/Surface/Outline.lean)・[Weave](../CM/Surface/Weave.lean) |
| 強調と角括弧の帰着 | [Tokens](../CM/Surface/Tokens.lean)・[MachineScan](../CM/Surface/MachineScan.lean)・[MachineEmph](../CM/Surface/MachineEmph.lean)・[Rounds](../CM/Surface/Rounds.lean)・[Rare](../CM/Surface/Rare.lean)・[NonIndexed](../CM/Surface/NonIndexed.lean) |
| IG の希少記号 | [Core](../CM/Surface/SmithCore.lean)・[Profile](../CM/Surface/SmithProfile.lean)・[Path](../CM/Surface/SmithPath.lean)・[Pump](../CM/Surface/SmithPump.lean)・[Bound](../CM/Surface/SmithBound.lean) |
| 解決済み構文木の定理と符号化 | [Whole](../CM/Whole.lean)・[Code](../CM/Whole/Code.lean)・[Read](../CM/Whole/Read.lean)・[Sharing](../CM/Whole/Sharing.lean) |
| 全文書の非 MCFL 性 | [Graph](../CM/Whole/Graph.lean)・[Lower](../CM/Whole/Lower.lean) |
| 参照・直接リンクの帰着 | [Triplicate](../CM/Whole/Triplicate.lean)・[Obstruction](../CM/Whole/Obstruction.lean)・[DirectProof](../CM/Whole/DirectProof.lean)・[DyckMCFL](../CM/Whole/DyckMCFL.lean) |
| 選択、強調、定義抽出と参照 | [Opening](../CM/Whole/Opening.lean)・[Priority](../CM/Whole/Priority.lean)・[Emphasis](../CM/Whole/Emphasis.lean)・[References](../CM/Whole/References.lean)・[Deferred](../CM/Whole/Deferred.lean)・[Analysis](../CM/Whole/Analysis.lean) |
| 型付き DSL と言語クラス | [Extensions](../CM/Extensions.lean)・[Language](../CM/Ext/Language.lean)・[CommonMark](../CM/Ext/CommonMark.lean) |
| 有限属性、スタック、先読み | [Attr](../CM/Ext/Attr.lean)・[Stack](../CM/Ext/Stack.lean)・[StackTest](../CM/Ext/StackTest.lean)・[Look](../CM/Ext/Look.lean)・[Combined](../CM/Ext/Combined.lean) |
| 字句と参照 | [PEG](../CM/Ext/PEG.lean)・[Boundary](../CM/Ext/Boundary.lean)・[Body](../CM/Ext/Body.lean)・[Label](../CM/Ext/Label.lean)・[Reference](../CM/Ext/Reference.lean)・[RefsLook](../CM/Ext/RefsLook.lean) |
| 文脈による選択 | [Priority](../CM/Ext/Priority.lean)・[Dash](../CM/Ext/Dash.lean)・[Indent](../CM/Ext/Indent.lean)・[Delim](../CM/Ext/Delim.lean)・[Nearest](../CM/Ext/Nearest.lean) |
| Aho の規則、帰納的定義、検査器、有界探索、表面構文 | [Indexed](../CM/Indexed.lean)・[IGSearch](../CM/IGSearch.lean)・[Notation](../CM/Notation.lean) |
| 入れ子リストの木クエリと純粋な文法 | [Nested](../CM/Nested.lean)・[NestedView](../CM/NestedView.lean)・[NestedIG](../CM/NestedIG.lean)・[NestedFSM](../CM/NestedFSM.lean) |
| 半線形性と全文字への持ち上げ | [Nonsemi](../CM/Nonsemi.lean)・[NestedCounts](../CM/NestedCounts.lean)・[FullParikh](../CM/FullParikh.lean) |
| 複数の閉じ候補、変換器、純粋な文法 | [MultiView](../CM/MultiView.lean)・[MultiTag](../CM/MultiTag.lean)・[Counted](../CM/Counted.lean)・[MultiIG](../CM/MultiIG.lean)・[RecognizeIG](../CM/RecognizeIG.lean) |
| MCFG と下界 | [MCFG](../CM/MCFG.lean)・[Linearization](../CM/Linearization.lean)・[Bound](../CM/Bound.lean)・[MCProjection](../CM/MCProjection.lean)・[NonMCFL](../CM/NonMCFL.lean) |
| 文書全体の推論規則 | [DocumentIG](../CM/DocumentIG.lean)・[ResolveProof](../CM/ResolveProof.lean) |
| ブロック243規則と導出 | [PageRules](../CM/PageRules.lean)・[PagePlan](../CM/PagePlan.lean)・[PageIG](../CM/PageIG.lean)・[PageProof](../CM/PageProof.lean) |
| インライン175規則と導出 | [SpanIG](../CM/SpanIG.lean)・[SpanProof](../CM/SpanProof.lean) |
| 共用の属性計算と出力 | [Block](../CM/Block.lean)・[Inline](../CM/Inline.lean)・[Lex](../CM/Lex.lean)・[Tree](../CM/Tree.lean)・[Html](../CM/Html.lean) |

`PageIG.derives_iff` はこのプロジェクトで定義した順序付きの文書導出と実行結果の同値を述べる。導出時には元の文字列を属性として保持する。全文書の IG は曖昧性を許す。純粋な規則で通る別の分割が属性評価で棄却されることも [負のテスト](../test/IndexedCheck.lean) で確認する。任意入力での導出成功、前版との全域での一致、自然言語仕様との同値は未証明である。

## 追加試験

次の比較でのみ Node.js の commonmark 0.31.2 と C 版 cmark 0.31.1 を使用する。`scripts/stress.py` の引数は手元の cmark 共有ライブラリである。Linux で実行した。Python による追加試験は CPython 3.12 を使用した。

```sh
d=$(mktemp -d)
npm install --prefix "$d" --ignore-scripts --no-audit --no-fund commonmark@0.31.2
export NODE_PATH="$d/node_modules"
node scripts/differential.cjs
python3 scripts/stress.py /path/to/libcmark.so --all > differences.jsonl
python3 scripts/surface_differential.py /path/to/libcmark.so
```

- [非 IL 性の帰着に使う19,624件](../results/history/surface-differential.txt) は、Lean、cmark、commonmark.js で HTML が全件一致した。3実装ともスタックとカウンタによる判定に一致した。
- [構成的に生成した1,843件](../results/history/differential.txt) は commonmark.js との比較で全件一致した。開発中に差を確認し、引用の中断規則と自動リンクの扱いを調整した。独立なホールドアウトとはみなさない。
- [疑似乱数による21,989件](../results/history/stress.txt) は重複しうる。C と JS が一致した20,664件ではすべて Lean も一致した。残りは C のみと一致が464件、JS のみと一致が852件、[三者が異なる例](../results/history/three-distinct.jsonl) が9件だった。[全差分](../results/history/differences.jsonl) は入力を含む。C と JS のどちらかを常に正解とする評価ではない。
- [文字表検査](../results/history/unicode.txt) は Unicode 15.1.0 の `UnicodeData.txt` と `CaseFolding.txt` を同じディレクトリに置いて `python3 scripts/tables.py /path/to/ucd --check` で再実行できる。標準ビルドに Unicode データファイルは不要。
