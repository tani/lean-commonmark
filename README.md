# CommonMark の変換文法を Lean で検証する

Lean 4.19.0 · CommonMark 0.31.2 · GPL-3.0-or-later

`cm` は型付き DSL の文書規則を直接評価し、原文から参照解決前の構文木と順序付き定義表を生成します。任意の入力で出力が一意に存在し、参照解決後の木と HTML が比較用パーサーに一致することを Lean で証明しています。公式例は **652/652 件で HTML が完全一致**しました。

## 型付き DSL

[型付き変換文法](docs/TransducerDSL.md) は [文書規則](CM/Transducer/CommonMark.lean) と [閉じた下位規則列](CM/Transducer/CommonMark.td) の二層からなります。既存の構文解析器から生成した下位規則列は `dispatch`、`step`、`resolve` の本体も含み、任意の Lean 関数を呼ぶ命令を持ちません。Lean カーネルが再構築した定義を検査します。

実行の入口は `CM.Transducer.execute s = grammar.denote s` です。下位規則と20個の再帰式はビルド時にコンパイルします。比較用の[証明](CM/Transducer/Verification.lean) は別モジュールにあります。

[同値性定理](results/dsl-statements.txt) · [回帰試験](results/dsl-check.txt) · [構文解析の測定値](results/dsl-benchmark.csv)

## 実行

```sh
lake build
printf '%s' '*Hello*' | .lake/build/bin/cm
printf '%s' '*Hello*' | .lake/build/bin/surface --tree
lake exe spec
```

全検査は `sh scripts/check.sh` で実行します。Lean 付属の Lake、Python 3、SHA-256 コマンドを使います。[実行例と検証手順](docs/Guide.md) に CLI、比較試験、ソース一覧があります。

## 形式化

[研究ノート](docs/Transducer.md) と [主定理](CM/Transducer.lean) が入口です。Lean から変換の定理を使う場合は `import CM.Transducer` で読み込めます。

| 問い | 結果 | 証明 |
|---|---|---|
| 全文書をどう変換するか | 順序付き遷移と無界の属性を使い、木と定義表を直接生成する | [Syntax](CM/Transducer/Syntax.lean) |
| 一つの IG が生成する操作列で足りるか | 各操作の読み書きが固定されたモデルでは、木の開閉記号だけを出力する場合も IL・MCFL ともに不十分 | [Trace](CM/Transducer/Trace.lean)・[Output](CM/Transducer/Output.lean) |
| 有限状態で扱える例はあるか | 指定のフェンス行に続く二文字のコード本文は、交替回数も文字数も無制限に扱える | [Literal](CM/Transducer/Literal.lean) |

[検査結果](results/transducer-check.txt)・[定理の型](results/transducer-statements.txt)・[依存公理](results/axioms.txt)・[例ごとの結果](results/spec-details.jsonl)

[研究履歴](docs/history/README.md) には同期注釈、有限交差性、連言付き IG、型付き拡張と旧版の証明を整理しました。全文書の正準注釈が有限個の IL の交差で記述できるかは未解決です。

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
