# CommonMark と Indexed Grammar を Lean で検証する

**Lean 4.19.0 / CommonMark 0.31.2 / 公式例 652件中652件が HTML 完全一致**

## 文字の役割と構文木の選択

[研究ノート](CommonMark-Choices.md)・[主要定理](CM/Sync/Choices.lean)・[型の一覧](results/choices-statements.txt)・[検査記録](results/choices-check.txt)

- 原文がチルダ $n$ 個、LF、チルダ $m$ 個だけからなる入力族（$n \ge 3, m > 0$）では、[正準注釈の全フィールドを通常の IL 2 個の共通部分で記述](CM/Sync/Choices/Exact.lean)できる。任意の幅を扱う。役割の正確な判定には有限状態では足りない。
- 全文書でも [木の選択だけで非 IL・非 MCFL](CM/Sync/Choices/Dependence.lean) となる。[空のキー表](CM/Sync/Choices/ForestLower.lean) に固定してもこの下界が残る。[キーの存在表](CM/Sync/Choices/Keys.lean) は直接復号できる注釈から有限状態で取得できる。
- [検証器](CM/Sync/Choices/Check.lean) は配置・役割・木を個別に判定する。任意入力での正しさを証明した。全文書の有限交差性は引き続き未解決である。新しい 3 個の IG は前版より厳しいが、役割が誤っている語も受理する。
- [実行経路の照合](results/choices-identity.txt) では `cm` と規則出力は旧ビルドと同一だった。`surface` はバイナリが変わり、1,706 入力で注釈と HTML が一致した。

## 文字同期注釈と有限個の IL の共通部分

[研究ノート](CommonMark-Sync.md)・[中心定理](CM/Sync.lean)・[定理の型](results/sync-statements.txt)・[全検査](results/sync-check.txt)

Unicode スカラーごとに原文 1 文字、役割、有限の木情報を対応付ける。**全文書の正準な同期注釈は IL にも MCFL にも属さない。有限個の IL の共通部分に属するかは未解決である。**

- [復元と同値性](CM/Sync/Document.lean) を全入力で証明した。全 652 例で木と HTML は直接復元できた。1 文字あたり平均 32 記号を超える場合は明示的に再解析する。全入力でこの上限を満たすかは未証明である。
- [構造だけの射影](CM/Sync/Shape.lean) は語彙値を持たない。[非所属の証明](CM/Sync/Lower.lean) はこの射影と、再解析の発生しない部分言語にも適用した。
- [段落とフェンスの観測](CM/Sync/Stage.lean) は通常の IL 2 個の交差である。木の型、パケット配置、役割の局所条件を加えた 3 個の IL の交差は正準な注釈をすべて含む。逆方向の反例と、[不足する二条件](CM/Sync/Boundary.lean) を証明した。
- [同期注釈導入時の実行ファイル比較](results/sync-identity.txt) も記録した。新しい実行ファイルを使うと原文に同期した列を確認できる。

```sh
printf '%s' '*a*' | .lake/build/bin/cmsync
printf '%s' '*a*' | .lake/build/bin/cmsync --full
printf '%s' '*a*' | .lake/build/bin/cmsync --direct-html
```

## 連言付きインデックス文法

[研究ノート](CommonMark-Conjunctive.md)・[型付き DSL](CM/Conjunctive.lean)・[探索器](CM/ConjunctiveSearch.lean)・[検査記録](results/conjunctive-check.txt)

- [有限 IG からの変換](CM/ConjunctiveIG.lean) は言語を保存する。既存のブロックとインラインの規則も移植した。
- [一段落の文法](CM/ConjunctiveSurface.lean) は強調と角括弧を同じ語で同時に検査する。[原文上の定理](CM/ConjunctiveMarkdown.lean) と [真の包含の証明](CM/ConjunctiveBoundary.lean) がある。
- [全文書の構造検査](CM/ConjunctiveTracks.lean) は必要条件であり、逆向きの反例も証明済み。全文書の正準な注釈を生成する CIG と、既存のパーサーとの同値性は未解決である。HTML 出力の実行経路は従来どおりである。

## 原文を一度だけ残す構文注釈

[研究ノート](CommonMark-Surface.md)・[中心定理](CM/Surface.lean)・[主要定理の型](results/surface-statements.txt)

**原文の各文字を一度だけ残し、構文タグを挿入した全文書の言語は IL にも MCFL にも属さない。** `CM.Surface.classification` は両方の非所属を外部の数学的仮定なしで証明する。`Faithful.lower_bounds` は同じ原文・木・定義の三射影を保つ任意の挿入位置に適用できる。

- [構文解析](CM/Surface/Syntax.lean) は参照キーの存在を調べる。参照先の値を引く処理は [解釈](CM/Surface/Interpret.lean) に分けた。すべての入力で解釈後の木と HTML がそれぞれ `CM.parse` と `CM.toHtml` に一致する。
- 非 IL 性には参照定義のない一段落で足りる。単独の `*` または `_` がテキスト葉として残ったことを表す `stray` とリンク・画像のタグを観測する。強調と角括弧から [スタックとカウンタの検査](CM/Surface/Obstruction.lean) を取り出し、[希少記号の定理](CM/Surface/SmithBound.lean) を適用する。
- 非 MCFL 性には文書がコードブロック一つかどうかだけを使う。[フェンス入力族をタグで囲み直した言語](CM/Surface/NonMCFL.lean) では [10 規則の IG](CM/Surface/FenceIG.lean) を構成し、IL と MCFL を分離した。
- 通常の `cm` は前版と[実行ファイル・規則出力が同一](results/surface-identity.txt)である。[HTML 変換の実測](results/surface-benchmark.txt)には各経路の処理内容を併記した。注釈の出力と参照解決前の木を確認するには `surface` を使う。全入力での三射影の証明とは別に、原文上の区間を [6,616 例で検査](test/SurfacePositions.lean) した。

## 前版の原文と解決済み構文木の対

[全文書の研究ノート](CommonMark-Whole.md)、[中心定理](CM/Whole.lean)、[主要定理の型](results/whole-statements.txt) に、入力と解決済み構文木を対にした言語の結果をまとめた。対象はリンク先の括弧に深さ上限を設けない `CM.Parses` である。

- 各リンクに URL とタイトルを展開する形式と、定義表の値を共有する形式の両方について、**全文書の非 MCFL 性を Lean で証明した**。先頭のコードブロックに対する有限状態の観測と2種類の重みを使う。
- どちらも IL だと仮定すると、一種類の括弧の Dyck 言語を三重コピーした言語が IL になる。展開形式では[同一キーの3参照](CM/Whole/Obstruction.lean)、値共有形式では[定義と2個の直接リンク](CM/Whole/DirectProof.lean)を使って Lean で帰着を証明した。この三重コピーが IL に入らないという[既知の結果](https://arxiv.org/pdf/2405.08988#page=8)を適用すると、両形式の非 IL 性が従う。文献の定理自体は未形式化で、`both_not_indexed_of_triple` の明示的な引数である。
- [強調の反復照合](CM/Whole/Emphasis.lean)、[参照の遅延解決](CM/Whole/Deferred.lean)、[優先順位](CM/Whole/Priority.lean)の検査を中間表現上の IG として分離した。[同じ文書に対する導出](CM/Whole/Analysis.lean)が元の解析結果と一致する。これらの検査を通常の HTML 変換時に追加実行する必要はない。

この実験で使った `347b6c7` の HTML 出力用の規則はその前の版 `308b93e` と同一である。CPU 時間の中央値の変化は[11組の計測](results/whole-benchmark.txt)で +5.3%、[21組の計測](results/whole-benchmark-long.txt)で −3.3% だった。測定条件と各符号化の適用範囲は研究ノートに記した。

## 木クエリの分離

[研究ノート](CommonMark-Indexed.md) に定義・証明・実験をまとめた。まず [分離定理](CM/IndexedResults.lean) と [8規則、9規則の純粋な文法](CM/LiteralIG.lean) を読むと、どの言語を証明対象にしたかが分かる。前版の CFG・Type-1 の証明と [前版の研究ノート](CommonMark-Grammar.md) も収録した。

- 入れ子リストにおける木クエリの正則制限は、元の文字を数えた Parikh 像が非半線形で、MCFL に属さない。これを正確に生成する8規則の Aho 型 IG を定義した。
- フェンスの候補行を任意個許す場合にも、9規則の IG と MCFL の分離を示した。チルダの出現位置を区別することが非半線形性にどう影響するかを証明した。
- どちらの木クエリでも、正則制限を外した逆像について非 MCFL 性を証明した。全 Markdown 文字列の適格性は自明である。
- 全文書には2個の有限 IG と選択規則・属性評価を組み合わせる。ブロック、インラインともに規則列を検査し、失敗時はエラーを返す。純粋な IG 単独で全文書の標準解釈を定めたという主張はしない。

## 型付き拡張の保守性

[拡張の研究ノート](CommonMark-Extensions.md) に、各機構の仮定、消去法、実際の CommonMark 規則との対応と未解決部分を整理した。

[Program](CM/Extensions.lean) の任意の項に対して、全入力で同じ語を生成する単一の有限 Aho 型 IG が存在する。逆に元の IG はそのまま埋め込める。中心定理は `CM.IG.Program.conservative` と `CM.IG.Program.expressivity` である。

- 規則単位で有限の継承・合成属性、スタック接頭辞の置換、スタック全体の正則検査、残り入力の先読み、両者の同時検査を使える。
- [Probe](CM/Ext/Probe.lean) は実行関数と有限状態での実現可能性の証明を対にする。現行の字句 PEG 全体について貪欲な反復と順序付き選択を含め、[一致終了位置](CM/Ext/Boundary.lean) まで検査できる。
- [CommonMark への適用](CM/Ext/CommonMark.lean) では、HTML の6候補、ラベル、裸のリンク先、字下げ、強調の局所条件などを扱う。全文書の候補探索・属性再生には、DSL への変換をまだ証明していない部分がある。

実行時はブロック243規則とインライン175規則を保ち、[索引付き検査器](CM/Ext/Runtime.lean) を使う。従来の判定との同値性を任意の証明書について証明した。公式例を3巡する CPU 時間の中央値はこの環境で0.779秒から0.343秒になった。[9組の全測定値](results/extension-benchmark.txt) を掲載する。

## 再現

Lean と付属の Lake 以外の Lean パッケージは不要。フル検査は Python 3 と SHA-256 コマンドも使う。比較用の C、JS 実装は公式試験に不要。

```sh
lake build
lake exe spec
sh scripts/check.sh
```

[検査スクリプト](scripts/check.sh) は同梱した公式 JSON の SHA-256、ビルド、652例、回帰試験、拡張の正負例、字句境界、全文書の符号化、2種類のコピーの帰着例、構文注釈と位置、19,608通りの操作列、同期注釈と直接復号、559宣言の依存公理、IG の正負例、AST の比較、インライン、実行ファイルを介した HTML 再検証を扱う。[前版のクリーンビルドの記録](results/clean-build.txt) と [公理の一覧](results/axioms.txt) を参照。例ごとの HTML のハッシュは [spec-details.jsonl](results/spec-details.jsonl) にある。次のコマンドで同じ形式を出力できる。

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
