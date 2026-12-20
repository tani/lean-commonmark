# CommonMark と Indexed Grammar を Lean で検証する

**Lean 4.19.0 / CommonMark 0.31.2 / 公式例 652件中652件が HTML 完全一致**

## CommonMark の変換文法

[研究ノート](CommonMark-Transducer.md)・[主要定理](CM/Transducer.lean)・[定理の型](results/transducer-statements.txt)・[試験記録](results/transducer-check.txt)

原文から参照解決前の木列と順序付き定義表を生成する。[属性付き変換規則](CM/Transducer/Syntax.lean) の全域性、機能性、現行パーサーとの同値性を Lean で証明した。

- [操作列による変換](CM/Transducer/Trace.lean) では各操作が原文を高々1文字読み、有限の出力列を書く。木の構造だけを要求しても、操作列の言語は IL と MCFL のどちらにも属さない。[木の完全な符号](CM/Transducer/Output.lean) にも同じ下界が成り立つ。
- [二文字のコード本文](CM/Transducer/Literal.lean) では、文字の切り替わり回数に制限を置かず、正則な操作列で構文木を出力できる。
- 全文書の属性付き規則では無界のデータと既存の優先順位付き遷移を使う。下界は単一の操作列言語を二つの準同型で読むモデルに対する結果である。

## 正準注釈の交差表現

[研究ノート](CommonMark-Meet.md)・[主要定理](CM/Meet.lean)・[Lean が検査した型](results/meet-statements.txt)・[試験記録](results/meet-check.txt)

対象は現行パーサーが選ぶ正準注釈の集合 `CM.Sync.language`。原文の各 Unicode スカラーに役割と構文木・定義表の符号を対応させる。原文だけならすべての文字列が許される。

| 全文書に対する命題 | 結果 | Lean |
|---|---|---|
| 構文木と HTML を復元できる | 証明済み。符号が収まらないときは原文から再解析する | [Document](CM/Sync/Document.lean) |
| 単一の IL または MCFL に属する | 両方とも否定 | [classification](CM/Sync.lean) |
| 可算個の通常の IG の共通部分で表せる | 証明済み。この構成の有限部分族はすべて不十分 | [grammars](CM/Meet.lean) |
| 入力長に依存しない有限個の IG の共通部分で表せる | **未証明**。異なる候補を分離する文法の大きさに一様な上限があることと同値 | [criterion](CM/Meet/Collision.lean)・[unique_iff](CM/Meet/Hull.lean) |

以前の3個の IG が正確なのは空入力と特定の2行フェンスだけである。[誤受理の下限](CM/Meet/Ambiguity.lean) と [固定したスタック操作による方法の限界](CM/Meet/Stacks.lean) を証明した。新たに、[二文字のコード本文を扱う無限の入力族](CM/Meet/Binary.lean) で、各文字の連続区間の個数を制限したときの有限交差性を証明した。

## 読み方

- 実行系は [ブロック規則](CM/PageRules.lean) と [インライン規則](CM/SpanIG.lean) を使う。順序付き選択と属性計算を含む。交差表現の存在証明では通常の [Aho 型 IG](CM/Indexed.lean) だけを数える。
- [文字同期注釈](CommonMark-Sync.md) と [役割・構文木の選択](CommonMark-Choices.md) が現在の対象を定義する。過去の異なる符号化、拡張 DSL、CIG と実験結果は [研究履歴](Research.md) にまとめた。
- `cmsync` は同期注釈を表示する。`--full` で符号の全体を、`--direct-html` で直接復号した HTML を確認できる。

## 再現

Lean と付属の Lake 以外の Lean パッケージは不要。フル検査は Python 3 と SHA-256 コマンドも使う。比較用の C、JS 実装は公式試験に不要。

```sh
lake build
lake exe spec
sh scripts/check.sh
```

[検査スクリプト](scripts/check.sh) は同梱した公式 JSON の SHA-256、ビルド、652例、回帰試験、拡張の正負例、字句境界、全文書の符号化、2種類のコピーの帰着例、構文注釈と位置、19,608通りの操作列、同期注釈と直接復号、注釈の改変と二文字のコード本文、672宣言の依存公理、IG の正負例、AST の比較、インライン、実行ファイルを介した HTML 再検証を扱う。[前版のクリーンビルドの記録](results/clean-build.txt) と [公理の一覧](results/axioms.txt) を参照。例ごとの HTML のハッシュは [spec-details.jsonl](results/spec-details.jsonl) にある。次のコマンドで同じ形式を出力できる。

```sh
python3 scripts/spec_details.py > my-results.jsonl
cmp my-results.jsonl results/spec-details.jsonl
```

`Test.lean` は全652件の連番と出力を検査する。比較用に前版の `CM.parse` も走らせるが、その結果は HTML の作成には使わない。`spec_details.py` は番号や期待値を渡さず、Markdown のみを `cm --jsonl` に送る。

## コマンドライン

`surface` は引数なしで JSON 配列を返す。各要素は原文の 1 文字または構文タグである。`--pretty` は目視用、`--tree` は解釈前の抽象構文木、`--html` は解釈後の HTML を出力する。`--jsonl` と `--html-jsonl` はそれぞれ注釈と HTML の一括処理用である。

```sh
printf '[x]: p(())\n\n[x] [x]' | .lake/build/bin/surface --pretty
printf '%s' '*a*' | .lake/build/bin/surface
```

以下は既存の `cm` の使用例である。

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

このコードは [Examples.lean](test/Examples.lean) で実行できる。探索と認識の例は順に `true`、`false`、`true`、`false` となる。汎用探索は規則数を上限にした深さ優先探索で、失敗はその上限内での結論である。公式試験には文字列を手掛かりに候補を選ぶ専用の探索と、同じ IG 証明書検査器を使う。

## ソースの案内

| 対象 | ファイル |
|---|---|
| 有限交差の必要十分条件 | [Meet](CM/Meet.lean)・[衝突の分離](CM/Meet/Collision.lean)・[有限候補への帰着](CM/Meet/Uniform.lean) |
| 同期注釈の正準性 | [Document](CM/Sync/Document.lean)・[選択条件](CM/Sync/Choices.lean)・[検証器](CM/Sync/Choices/Check.lean) |
| 原文の構文注釈と射影 | [Surface](CM/Surface.lean)・[Annotation](CM/Surface/Annotation.lean)・[Outline](CM/Surface/Outline.lean)・[Weave](CM/Surface/Weave.lean) |
| 強調と角括弧の帰着 | [Tokens](CM/Surface/Tokens.lean)・[MachineScan](CM/Surface/MachineScan.lean)・[MachineEmph](CM/Surface/MachineEmph.lean)・[Rounds](CM/Surface/Rounds.lean)・[Rare](CM/Surface/Rare.lean)・[NonIndexed](CM/Surface/NonIndexed.lean) |
| IG の希少記号 | [Core](CM/Surface/SmithCore.lean)・[Profile](CM/Surface/SmithProfile.lean)・[Path](CM/Surface/SmithPath.lean)・[Pump](CM/Surface/SmithPump.lean)・[Bound](CM/Surface/SmithBound.lean) |
| 解決済み構文木の定理と符号化 | [Whole](CM/Whole.lean)・[Code](CM/Whole/Code.lean)・[Read](CM/Whole/Read.lean)・[Sharing](CM/Whole/Sharing.lean) |
| 全文書の非 MCFL 性 | [Graph](CM/Whole/Graph.lean)・[Lower](CM/Whole/Lower.lean) |
| 参照・直接リンクの帰着 | [Triplicate](CM/Whole/Triplicate.lean)・[Obstruction](CM/Whole/Obstruction.lean)・[DirectProof](CM/Whole/DirectProof.lean)・[DyckMCFL](CM/Whole/DyckMCFL.lean) |
| 選択、強調、定義抽出と参照 | [Opening](CM/Whole/Opening.lean)・[Priority](CM/Whole/Priority.lean)・[Emphasis](CM/Whole/Emphasis.lean)・[References](CM/Whole/References.lean)・[Deferred](CM/Whole/Deferred.lean)・[Analysis](CM/Whole/Analysis.lean) |
| 型付き DSL と言語クラス | [Extensions](CM/Extensions.lean)・[Language](CM/Ext/Language.lean)・[CommonMark](CM/Ext/CommonMark.lean) |
| 有限属性、スタック、先読み | [Attr](CM/Ext/Attr.lean)・[Stack](CM/Ext/Stack.lean)・[StackTest](CM/Ext/StackTest.lean)・[Look](CM/Ext/Look.lean)・[Combined](CM/Ext/Combined.lean) |
| 字句と参照 | [PEG](CM/Ext/PEG.lean)・[Boundary](CM/Ext/Boundary.lean)・[Body](CM/Ext/Body.lean)・[Label](CM/Ext/Label.lean)・[Reference](CM/Ext/Reference.lean)・[RefsLook](CM/Ext/RefsLook.lean) |
| 文脈による選択 | [Priority](CM/Ext/Priority.lean)・[Dash](CM/Ext/Dash.lean)・[Indent](CM/Ext/Indent.lean)・[Delim](CM/Ext/Delim.lean)・[Nearest](CM/Ext/Nearest.lean) |
| Aho の規則、帰納的定義、検査器、有界探索、表面構文 | [Indexed](CM/Indexed.lean)・[IGSearch](CM/IGSearch.lean)・[Notation](CM/Notation.lean) |
| 入れ子リストの木クエリと純粋な文法 | [Nested](CM/Nested.lean)・[NestedView](CM/NestedView.lean)・[NestedIG](CM/NestedIG.lean)・[NestedFSM](CM/NestedFSM.lean) |
| 半線形性と全文字への持ち上げ | [Nonsemi](CM/Nonsemi.lean)・[NestedCounts](CM/NestedCounts.lean)・[FullParikh](CM/FullParikh.lean) |
| 複数の閉じ候補、変換器、純粋な文法 | [MultiView](CM/MultiView.lean)・[MultiTag](CM/MultiTag.lean)・[Counted](CM/Counted.lean)・[MultiIG](CM/MultiIG.lean)・[RecognizeIG](CM/RecognizeIG.lean) |
| MCFG と下界 | [MCFG](CM/MCFG.lean)・[Linearization](CM/Linearization.lean)・[Bound](CM/Bound.lean)・[MCProjection](CM/MCProjection.lean)・[NonMCFL](CM/NonMCFL.lean) |
| 文書全体の推論規則 | [DocumentIG](CM/DocumentIG.lean)・[ResolveProof](CM/ResolveProof.lean) |
| ブロック243規則と導出 | [PageRules](CM/PageRules.lean)・[PagePlan](CM/PagePlan.lean)・[PageIG](CM/PageIG.lean)・[PageProof](CM/PageProof.lean) |
| インライン175規則と導出 | [SpanIG](CM/SpanIG.lean)・[SpanProof](CM/SpanProof.lean) |
| 共用の属性計算と出力 | [Block](CM/Block.lean)・[Inline](CM/Inline.lean)・[Lex](CM/Lex.lean)・[Tree](CM/Tree.lean)・[Html](CM/Html.lean) |

`PageIG.derives_iff` はこのプロジェクトで定義した順序付きの文書導出と実行結果の同値を述べる。導出時には元の文字列を属性として保持する。全文書の IG は曖昧性を許す。純粋な規則で通る別の分割が属性評価で棄却されることも [負のテスト](test/IndexedCheck.lean) で確認する。任意入力での導出成功、前版との全域での一致、自然言語仕様との同値は未証明である。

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

- [非 IL 性の帰着に使う19,624件](results/surface-differential.txt) は、Lean、cmark、commonmark.js で HTML が全件一致した。3実装ともスタックとカウンタによる判定に一致した。
- [構成的に生成した1,843件](results/differential.txt) は commonmark.js との比較で全件一致した。開発中に差を確認し、引用の中断規則と自動リンクの扱いを調整した。独立なホールドアウトとはみなさない。
- [疑似乱数による21,989件](results/stress.txt) は重複しうる。C と JS が一致した20,664件ではすべて Lean も一致した。残りは C のみと一致が464件、JS のみと一致が852件、[三者が異なる例](results/three-distinct.jsonl) が9件だった。[全差分](results/differences.jsonl) は入力を含む。C と JS のどちらかを常に正解とする評価ではない。
- [文字表検査](results/unicode.txt) は Unicode 15.1.0 の `UnicodeData.txt` と `CaseFolding.txt` を同じディレクトリに置いて `python3 scripts/tables.py /path/to/ucd --check` で再実行できる。標準ビルドに Unicode データファイルは不要。

## 出典と再配布

- John MacFarlane, [CommonMark Spec 0.31.2](https://spec.commonmark.org/0.31.2/), 2024-01-28。公式例は [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) に従い無変更で同梱。[元のライセンス](licenses/CommonMark.txt)。
- [Unicode 15.1.0](https://www.unicode.org/Public/15.1.0/ucd/) 由来の文字クラスとケースフォールドは [Unicode ライセンス](licenses/Unicode.txt) を参照。
- CPython の HTML5 名前付き文字参照表は [Python ライセンス](licenses/Python.txt) を参照。変換手順とデータの照合値は [生成スクリプト](scripts/tables.py) に収録。
- 比較対象の [cmark](https://github.com/commonmark/cmark) と [commonmark.js](https://github.com/commonmark/commonmark.js) は本体には含めていない。

## License

SPDX-License-Identifier: GPL-3.0-or-later

You may redistribute and modify the original code, proofs, scripts, and documentation in this project under the terms of the GNU General Public License as published by the Free Software Foundation, either version 3 of the License or (at your option) any later version.

This project is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY, including the implied warranties of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See [LICENSE](LICENSE) for the full terms.

Third-party materials retain their respective licenses. These include the [CommonMark examples](licenses/CommonMark.txt), [Unicode data](licenses/Unicode.txt), and [Python character references](licenses/Python.txt).
