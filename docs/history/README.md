# 過去の形式化と検証結果

[現在の変換文法](../Transducer.md)・[実行手順](../../README.md)

## 正準注釈の交差表現

[研究ノート](Meet.md)・[主要定理](../../CM/Meet.lean)・[Lean が検査した型](../../results/history/meet-statements.txt)・[試験記録](../../results/history/meet-check.txt)

対象は現行パーサーが選ぶ正準注釈の集合 `CM.Sync.language`。原文の各 Unicode スカラーに役割と構文木・定義表の符号を対応させる。原文だけならすべての文字列が許される。

| 全文書に対する命題 | 結果 | Lean |
|---|---|---|
| 構文木と HTML を復元できる | 証明済み。符号が収まらないときは原文から再解析する | [Document](../../CM/Sync/Document.lean) |
| 単一の IL または MCFL に属する | 両方とも否定 | [classification](../../CM/Sync.lean) |
| 可算個の通常の IG の共通部分で表せる | 証明済み。この構成の有限部分族はすべて不十分 | [grammars](../../CM/Meet.lean) |
| 入力長に依存しない有限個の IG の共通部分で表せる | **未証明**。異なる候補を分離する文法の大きさに一様な上限があることと同値 | [criterion](../../CM/Meet/Collision.lean)・[unique_iff](../../CM/Meet/Hull.lean) |

以前の3個の IG が正確なのは空入力と特定の2行フェンスだけである。[誤受理の下限](../../CM/Meet/Ambiguity.lean) と [固定したスタック操作による方法の限界](../../CM/Meet/Stacks.lean) を証明した。新たに、[二文字のコード本文を扱う無限の入力族](../../CM/Meet/Binary.lean) で、各文字の連続区間の個数を制限したときの有限交差性を証明した。

## 文字の役割と構文木の選択

[研究ノート](Choices.md)・[主要定理](../../CM/Sync/Choices.lean)・[型の一覧](../../results/history/choices-statements.txt)・[検査記録](../../results/history/choices-check.txt)

- 原文がチルダ $n$ 個、LF、チルダ $m$ 個だけからなる入力族（$n \ge 3, m > 0$）では、[正準注釈の全フィールドを通常の IL 2 個の共通部分で記述](../../CM/Sync/Choices/Exact.lean)できる。任意の幅を扱う。役割の正確な判定には有限状態では足りない。
- 全文書でも [木の選択だけで非 IL・非 MCFL](../../CM/Sync/Choices/Dependence.lean) となる。[空のキー表](../../CM/Sync/Choices/ForestLower.lean) に固定してもこの下界が残る。[キーの存在表](../../CM/Sync/Choices/Keys.lean) は直接復号できる注釈から有限状態で取得できる。
- [検証器](../../CM/Sync/Choices/Check.lean) は配置・役割・木を個別に判定する。任意入力での正しさを証明した。全文書の有限交差性は引き続き未解決である。新しい 3 個の IG は前版より厳しいが、役割が誤っている語も受理する。
- [実行経路の照合](../../results/history/choices-identity.txt) では `cm` と規則出力は旧ビルドと同一だった。`surface` はバイナリが変わり、1,706 入力で注釈と HTML が一致した。

## 文字同期注釈と有限個の IL の共通部分

[研究ノート](Sync.md)・[中心定理](../../CM/Sync.lean)・[定理の型](../../results/history/sync-statements.txt)・[全検査](../../results/history/sync-check.txt)

Unicode スカラーごとに原文 1 文字、役割、有限の木情報を対応付ける。**全文書の正準な同期注釈は IL にも MCFL にも属さない。有限個の IL の共通部分に属するかは未解決である。**

- [復元と同値性](../../CM/Sync/Document.lean) を全入力で証明した。全 652 例で木と HTML は直接復元できた。1 文字あたり平均 32 記号を超える場合は明示的に再解析する。全入力でこの上限を満たすかは未証明である。
- [構造だけの射影](../../CM/Sync/Shape.lean) は語彙値を持たない。[非所属の証明](../../CM/Sync/Lower.lean) はこの射影と、再解析の発生しない部分言語にも適用した。
- [段落とフェンスの観測](../../CM/Sync/Stage.lean) は通常の IL 2 個の交差である。木の型、パケット配置、役割の局所条件を加えた 3 個の IL の交差は正準な注釈をすべて含む。逆方向の反例と、[不足する二条件](../../CM/Sync/Boundary.lean) を証明した。
- [同期注釈導入時の実行ファイル比較](../../results/history/sync-identity.txt) も記録した。新しい実行ファイルを使うと原文に同期した列を確認できる。

```sh
printf '%s' '*a*' | .lake/build/bin/cmsync
printf '%s' '*a*' | .lake/build/bin/cmsync --full
printf '%s' '*a*' | .lake/build/bin/cmsync --direct-html
```

## 連言付きインデックス文法

[研究ノート](Conjunctive.md)・[型付き DSL](../../CM/Conjunctive.lean)・[探索器](../../CM/ConjunctiveSearch.lean)・[検査記録](../../results/history/conjunctive-check.txt)

- [有限 IG からの変換](../../CM/ConjunctiveIG.lean) は言語を保存する。既存のブロックとインラインの規則も移植した。
- [一段落の文法](../../CM/ConjunctiveSurface.lean) は強調と角括弧を同じ語で同時に検査する。[原文上の定理](../../CM/ConjunctiveMarkdown.lean) と [真の包含の証明](../../CM/ConjunctiveBoundary.lean) がある。
- [全文書の構造検査](../../CM/ConjunctiveTracks.lean) は必要条件であり、逆向きの反例も証明済み。全文書の正準な注釈を生成する CIG と、既存のパーサーとの同値性は未解決である。HTML 出力の実行経路は従来どおりである。

## 原文を一度だけ残す構文注釈

[研究ノート](Surface.md)・[中心定理](../../CM/Surface.lean)・[主要定理の型](../../results/history/surface-statements.txt)

**原文の各文字を一度だけ残し、構文タグを挿入した全文書の言語は IL にも MCFL にも属さない。** `CM.Surface.classification` は両方の非所属を外部の数学的仮定なしで証明する。`Faithful.lower_bounds` は同じ原文・木・定義の三射影を保つ任意の挿入位置に適用できる。

- [構文解析](../../CM/Surface/Syntax.lean) は参照キーの存在を調べる。参照先の値を引く処理は [解釈](../../CM/Surface/Interpret.lean) に分けた。すべての入力で解釈後の木と HTML がそれぞれ `CM.parse` と `CM.toHtml` に一致する。
- 非 IL 性には参照定義のない一段落で足りる。単独の `*` または `_` がテキスト葉として残ったことを表す `stray` とリンク・画像のタグを観測する。強調と角括弧から [スタックとカウンタの検査](../../CM/Surface/Obstruction.lean) を取り出し、[希少記号の定理](../../CM/Surface/SmithBound.lean) を適用する。
- 非 MCFL 性には文書がコードブロック一つかどうかだけを使う。[フェンス入力族をタグで囲み直した言語](../../CM/Surface/NonMCFL.lean) では [10 規則の IG](../../CM/Surface/FenceIG.lean) を構成し、IL と MCFL を分離した。
- 通常の `cm` は前版と[実行ファイル・規則出力が同一](../../results/history/surface-identity.txt)である。[HTML 変換の実測](../../results/history/surface-benchmark.txt)には各経路の処理内容を併記した。注釈の出力と参照解決前の木を確認するには `surface` を使う。全入力での三射影の証明とは別に、原文上の区間を [6,616 例で検査](../../test/SurfacePositions.lean) した。

## 前版の原文と解決済み構文木の対

[全文書の研究ノート](Whole.md)、[中心定理](../../CM/Whole.lean)、[主要定理の型](../../results/history/whole-statements.txt) に、入力と解決済み構文木を対にした言語の結果をまとめた。対象はリンク先の括弧に深さ上限を設けない `CM.Parses` である。

- 各リンクに URL とタイトルを展開する形式と、定義表の値を共有する形式の両方について、**全文書の非 MCFL 性を Lean で証明した**。先頭のコードブロックに対する有限状態の観測と2種類の重みを使う。
- どちらも IL だと仮定すると、一種類の括弧の Dyck 言語を三重コピーした言語が IL になる。展開形式では[同一キーの3参照](../../CM/Whole/Obstruction.lean)、値共有形式では[定義と2個の直接リンク](../../CM/Whole/DirectProof.lean)を使って Lean で帰着を証明した。この三重コピーが IL に入らないという[既知の結果](https://arxiv.org/pdf/2405.08988#page=8)を適用すると、両形式の非 IL 性が従う。文献の定理自体は未形式化で、`both_not_indexed_of_triple` の明示的な引数である。
- [強調の反復照合](../../CM/Whole/Emphasis.lean)、[参照の遅延解決](../../CM/Whole/Deferred.lean)、[優先順位](../../CM/Whole/Priority.lean)の検査を中間表現上の IG として分離した。[同じ文書に対する導出](../../CM/Whole/Analysis.lean)が元の解析結果と一致する。これらの検査を通常の HTML 変換時に追加実行する必要はない。

この実験で使った `347b6c7` の HTML 出力用の規則はその前の版 `308b93e` と同一である。CPU 時間の中央値の変化は[11組の計測](../../results/history/whole-benchmark.txt)で +5.3%、[21組の計測](../../results/history/whole-benchmark-long.txt)で −3.3% だった。測定条件と各符号化の適用範囲は研究ノートに記した。

## 木クエリの分離

[研究ノート](Indexed.md) に定義・証明・実験をまとめた。まず [分離定理](../../CM/IndexedResults.lean) と [8規則、9規則の純粋な文法](../../CM/LiteralIG.lean) を読むと、どの言語を証明対象にしたかが分かる。前版の CFG・Type-1 の証明と [前版の研究ノート](Grammar.md) も収録した。

- 入れ子リストにおける木クエリの正則制限は、元の文字を数えた Parikh 像が非半線形で、MCFL に属さない。これを正確に生成する8規則の Aho 型 IG を定義した。
- フェンスの候補行を任意個許す場合にも、9規則の IG と MCFL の分離を示した。チルダの出現位置を区別することが非半線形性にどう影響するかを証明した。
- どちらの木クエリでも、正則制限を外した逆像について非 MCFL 性を証明した。全 Markdown 文字列の適格性は自明である。
- 全文書には2個の有限 IG と選択規則・属性評価を組み合わせる。ブロック、インラインともに規則列を検査し、失敗時はエラーを返す。純粋な IG 単独で全文書の標準解釈を定めたという主張はしない。

## 型付き拡張の保守性

[拡張の研究ノート](Extensions.md) に、各機構の仮定、消去法、実際の CommonMark 規則との対応と未解決部分を整理した。

[Program](../../CM/Extensions.lean) の任意の項に対して、全入力で同じ語を生成する単一の有限 Aho 型 IG が存在する。逆に元の IG はそのまま埋め込める。中心定理は `CM.IG.Program.conservative` と `CM.IG.Program.expressivity` である。

- 規則単位で有限の継承・合成属性、スタック接頭辞の置換、スタック全体の正則検査、残り入力の先読み、両者の同時検査を使える。
- [Probe](../../CM/Ext/Probe.lean) は実行関数と有限状態での実現可能性の証明を対にする。現行の字句 PEG 全体について貪欲な反復と順序付き選択を含め、[一致終了位置](../../CM/Ext/Boundary.lean) まで検査できる。
- [CommonMark への適用](../../CM/Ext/CommonMark.lean) では、HTML の6候補、ラベル、裸のリンク先、字下げ、強調の局所条件などを扱う。全文書の候補探索・属性再生には、DSL への変換をまだ証明していない部分がある。

実行時はブロック243規則とインライン175規則を保ち、[索引付き検査器](../../CM/Ext/Runtime.lean) を使う。従来の判定との同値性を任意の証明書について証明した。公式例を3巡する CPU 時間の中央値はこの環境で0.779秒から0.343秒になった。[9組の全測定値](../../results/history/extension-benchmark.txt) を掲載する。
