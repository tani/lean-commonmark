# CommonMark の型付き変換文法

Lean 4.19.0 · CommonMark 0.31.2

## 構文解析器を実行する

```sh
lake build cm
printf '%s' '# *Hello*' | .lake/build/bin/cm
```

出力は `<h1><em>Hello</em></h1>`。構文木が必要な場合は `lake exe surface --tree` に同じ入力を渡す。Lean からは次のように実行する。

```lean
import CM.Transducer.CommonMark
#eval CM.Transducer.execute "# *Hello*"
```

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
| プロジェクトの定義 | 400 | 386個を再構築し、帰納型の分岐子 `casesOn` 14個を照合して共有 |
| Init・Std の定義 | 603 | 展開した型と本体の一致を確認して共有 |
| 帰納型、構築子、再帰子 | 364 | 126型、200構築子、38再帰子 |
| 証明定数 | 148 | 型の整合性や停止性などに使用 |
| 不透明な計算操作 | 2 | `String.hash`、`System.Platform.getNumBits` |

合計1,517宣言。1,003個の定義に型と本体を合わせて55,385個の局所ノードがある。これに加えて、20個の再帰規則が実行用の式を持つ。追加分は2,450ノードである。ラムダ抽象と依存関数型も表現できるため、有限個の命令を持つことから、有限状態性、IL への還元可能性、線形時間性は導けない。

### ファイル形式と型検査

`["atom", 名前]` は基礎記号を宣言する。`["rule", 名前, 宇宙変数, 型番号, 本体番号, ノード列]` は定義を宣言する。番号は各規則内で0から始まる。大域参照は登録済みの記号に限定する。再帰規則には第7要素として実行用の規則を一つ付ける。その本体の中だけは自分自身も参照できる。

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

## 文法から実行コードを作る

```lean
def execute (s : String) : Surface.Document := grammar.denote s
```

`Flow.denote` が上位の文書規則を評価する。4個の入口は `CommonMark.td` から再構築した名前空間 `CM.Transducer.Generated` の定義を呼ぶ。従来の解析関数への `csimp` 置換はすべて外した。ビルド時に下位規則をコンパイルするため、文書ごとの JSON の読み込みは発生しない。実行時には `dispatch`、`step`、`resolve` も生成したコードを使う。参照値の検索と HTML レンダリングは構文木を受け取る後段の処理である。

Lean 4.19 のコード生成器は、カーネル用の `List.brecOn` などをそのまま実行できない。そこでエクスポート時に再帰定義の実行用の式も同じ命令列に変換して保存する。ローダーは式の自由な自己参照を束縛し、`(τ → τ)` 型の本体としてカーネルで検査する。コード生成時には Lean の再帰実装用の名前 `_unsafe_rec` と `.partial` を使う。パターン照合と射影を生成済みの定義から展開し、末尾呼び出しを残す。

`CM/Transducer/Verification.lean` が参照実装との比較を担う。実行モジュールはこの証明をインポートしない。`compiled_eq` は全域のカーネル項を比較し、`grammar_eq` は上位規則と参照実装を結ぶ。`native_eq` は `execute` の定義から反射律で従う。**別に格納した再帰式の停止性や、カーネル項から実行用の再帰式への変換の正しさまでは証明していない。** 再生成一致、依存先の監査、実際の入出力で検査する。

## 規則だけを変更する実験

`python3 scripts/check_variant.py` は一時ディレクトリで `CM.BlockGrammar.openingRules` の ATX 見出しの文字コードだけを35から64へ変える。文書規則と参照実装は変更しない。

| 入力 | 通常の文法 | 変更した文法 |
|---|---|---|
| `# title` | レベル1の見出し | 段落 |
| `@ title` | 段落 | レベル1の見出し |

`scripts/check_native.py` は Lean 4.19 が生成した C を調べ、4個の入口と3個の制御関数が生成されること、従来の CM 解析関数への直接呼び出しがないこと、4個の実行ファイルが文書規則を評価することを検査する。標準ライブラリの特殊化とデータ型などは共有する。

## 再現

```sh
lake build CM.Transducer CM.Transducer.DSL.Export
lake env lean scripts/show_transducer.lean
lake env lean test/DSL.lean
lake env lean --run test/Transducer.lean
lake exe transducer_bench
sh scripts/check.sh
```

文法ファイルを直接編集して試す場合は `lake clean && lake build cm` で再ビルドする。比較用の証明は文法が変われば失敗しうる。次の再生成手順は参照実装を更新した場合に限る。実行すると文法ファイルへの直接編集は上書きされる。

```sh
lake build CM.Surface.Syntax CM.Transducer.DSL.Export
lake env lean scripts/export_transducer.lean
lake clean
lake build CM.Transducer CM.Transducer.DSL.Export
lake env lean test/DSL.lean
```

`test/DSL.lean` は規則の再生成結果、実際に生成された定義の依存先、型違反や外部関数の拒否を検査する。検査記録は `results/dsl-check.txt`、定理の型は `results/dsl-statements.txt` にある。

## 検証結果

CommonMark 0.31.2 の公式652例で、構文木、HTML、独立復号の照合に成功した。公式例以外の7,715入力でも参照解決前後の構文木がいずれも参照実装と一致した。公理監査は686宣言を検査し、依存する公理は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。

ネイティブ実行で全例の構文出力の一致を確認後、両実装を予熱し、先に測る実装を交互に入れ替えて12組測定した。1回は652例を5周する。中央値は従来版 66.86 ms、DSL 版 76.34 ms（中央値の比 1.142）。JSON 読み込み、参照解決、HTML 生成、文法のコンパイルは計時に含めていない。入力一般での速度保証はない。生の測定値は `results/dsl-benchmark.csv` にある。

SPDX-License-Identifier: GPL-3.0-or-later
