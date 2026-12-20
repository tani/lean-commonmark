# CommonMark の型付き変換文法

Lean 4.19.0 · CommonMark 0.31.2

## 何を証明したか

入力は原文、出力は参照解決前の木列と順序付き定義表である。`CM.Transducer.grammar_eq` は任意の入力について文法の意味が `CM.Surface.parse` と等しいことを述べる。`grammar_iff` で従来の導出判断と接続し、`grammar_semantics` で参照解決後の木と HTML がそれぞれ `CM.parse`、`CM.toHtml` に一致することを示した。自然言語で書かれた規格そのものとの全入力での同値性は主張しない。

以前の推論規則で属性演算として使っていた `dispatch`、`step`、`resolve` は、今回の規則ファイルに本体を持つ。3個の等式は `dispatch_eq`、`step_eq`、`resolve_eq` として独立にも検査する。

## 文書規則

`CM/Transducer/CommonMark.lean` から抜粋する。

```lean
def forest : Flow (List Block × References.Tape) (List Surface.Tree) :=
  .both (.second ⟶ᵀ .keys) .first ⟶ᵀ .each .tree

def grammar : Flow String Surface.Document :=
  .normalize ⟶ᵀ .blocks ⟶ᵀ .both .second forest ⟶ᵀ .document
```

`f ⟶ᵀ g` は逐次合成、`both` は同じ入力に対する二つの変換、`each` は環境を共有した列変換である。ブロック列と定義表に分けた後、定義表はそのまま最終出力へ残す。木を組み立てる際には定義の有無だけを渡す。

`Flow A B` の構築子は型の合う接続だけを許す。任意の `A → B` を受け取って変換器にする構築子はない。`normalize`、`blocks`、`keys`、`tree` は下位文法の固定された入口を呼ぶ。`document` はデータ構築子である。

## 下位文法

下位言語は依存型付きラムダ計算、帰納型の構築子・再帰子、有限の基礎操作を使う。再帰、畳み込み、優先順位、スタック操作は同じ構文に展開される。例えば `step` は候補を優先順にたどる `List.findSome?` への適用である。`findSome?` と候補関数もそれぞれ規則を持つ。`resolve` は逆順にしたスタックへの二つの畳み込みになる。入れ子の閉じ処理や `dispatch` の継続も、局所束縛と適用で表現する。

`CM/Transducer/CommonMark.td` は JSON Lines で保存した閉じた規則列である。人が読む文書規則と、機械が読む型付き中間表現を分けている。低水準の規則は既存の定義をオフラインで展開して得た。個別の構文規則を手作業で独立に再発明したわけではない。通常の読み込みでエクスポーターは使わない。

| 宣言 | 個数 | 扱い |
|---|---:|---|
| プロジェクトの定義 | 400 | `CM.Transducer.Generated` 以下に再構築 |
| Init・Std の定義 | 603 | 展開した型と本体の一致を確認して共有 |
| 帰納型、構築子、再帰子 | 364 | 126型、200構築子、38再帰子 |
| 証明定数 | 148 | 型の整合性や停止性などに使用 |
| 不透明な計算操作 | 2 | `String.hash`、`System.Platform.getNumBits` |

合計1,517宣言。1,003個の定義に型と本体を合わせて55,385個の局所ノードがある。ラムダ抽象と依存関数型も表現できるため、有限個の命令を持つことから、有限状態性、IL への還元可能性、線形時間性は導けない。

### ファイル形式と型検査

`["atom", 名前]` は基礎記号を宣言する。`["rule", 名前, 宇宙変数, 型番号, 本体番号, ノード列]` は定義を宣言する。番号は各規則内で0から始まる。大域参照はすでに登録された記号だけを参照できる。

| 命令 | 意味 |
|---|---|
| `v` | de Bruijn 添字による束縛変数 |
| `s` | ソート |
| `n`、`t` | 自然数、文字列リテラル |
| `r` | 既出の規則または基礎記号の参照と宇宙の具体化 |
| `p` | 帰納型のフィールド射影 |
| `a` | 関数適用 |
| `l`、`f` | ラムダ抽象、依存関数型 |
| `w` | 局所定義 |

ファイルの生の構文は型検査前のデータである。ローダーはスコープと辺を検査し、Lean のカーネルで各新規定義の型を検査する。型検査器を別途実装する方法は採用していない。標準ライブラリを共有する場合も、名前だけではリンクできない。一般の定義、任意の不透明な関数、未束縛参照、任意の外部呼び出し命令を基礎記号としては受け付けない。既存のデータ型、再帰子、証明は Lean 環境から供給される。

具体例として文字列の恒等変換は次の二行になる。

```json
["atom","String"]
["rule","identity",[],1,3,[["r","String"],["f",0,0,0],["v",0],["l",0,0,2]]]
```

0番は `String`、1番は `String → String`、2番は変数、3番は抽象である。大域の名前を `CM.Surface.parse` に書き換えても、既出の規則にその定義がなければ呼び出せない。

## 同値性と実行経路

1. `compiled_eq` で再構築した全体の定義と元の関数をカーネルの定義的等価性で比較する。各入口も同じ方法で検査する。等式の証明項は `Eq.refl` であり、両辺が変換可能でなければ検査は失敗する。
2. `grammar_eq` で読みやすい型付き文書規則と既存の構文解析器を結び、`grammar_compiled` で下位文法との一致も示す。
3. `native_eq` で実行用の合成と文書規則の一致を証明する。コンパイル時には4個の入口ごとの証明を `csimp` に登録し、検証済みの既存コードを共有する。文書全体を元のパーサーに置換する規則はない。実行時に JSON を解釈する費用もない。

これは特定の文法の同値性証明である。任意の入力プログラムに対するエクスポーターや Lean コンパイラの正しさは定理の対象外である。対象は構文解析までであり、後続の参照解決と HTML レンダラーは意味処理として分離している。

## 再現

```sh
lake build CM.Transducer CM.Transducer.DSL.Export
lake env lean scripts/show_transducer.lean
lake env lean test/DSL.lean
lake env lean --run test/Transducer.lean
lake exe transducer_bench
sh scripts/check.sh
```

規則を変更する場合は、読みやすい元の定義を編集し、次を実行する。`include_str` が読み込むファイルを変更したときは、読み込み側の再ビルドも行う。

```sh
lake build CM.Surface.Syntax CM.Transducer.DSL.Export
lake env lean scripts/export_transducer.lean
lake build CM.Transducer
lake env lean test/DSL.lean
```

`test/DSL.lean` は規則の再生成結果、実際に生成された定義の依存先、型違反や外部関数の拒否を検査する。検査記録は `results/dsl-check.txt`、定理の型は `results/dsl-statements.txt` にある。

## 検証結果

CommonMark 0.31.2 の公式652例で、構文木、HTML、独立復号の照合に成功した。公理監査は686宣言を検査し、依存する公理は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。

ネイティブ実行で全例の構文出力の一致を確認後、両実装を予熱し、先に測る実装を交互に入れ替えて12組測定した。1回は652例を5周する。中央値は従来版 46.02 ms、DSL 版 45.28 ms（中央値の比 0.984）。JSON 読み込み、参照解決、HTML 生成、文法のコンパイルは計時に含めていない。4個の入口で検証済みのコードを共有する実行経路の測定値であり、入力一般での速度保証はない。生の測定値は `results/dsl-benchmark.csv` にある。

SPDX-License-Identifier: GPL-3.0-or-later
