# CommonMark の構文解析グラフは indexed language か

Lean 4.19.0 ・ CommonMark 0.31.2 ・ 2026年12月20日

## 結論

入力を残し、解決済み構文木の各リンクに URL とタイトルを記録すると、**全文書の符号化言語は MCFL にも IL にも属さない**。URL とタイトルが定義表にあるときに値を共有する符号化でも、別の理由で同じ結論を得る。いずれもリンク先の括弧に固定の深さ制限を置かない解析を対象とする。

非 MCFL 性の証明は Lean 内で完結している。非 IL 性については、両形式から一種類の括弧の Dyck 言語の三重コピーへの帰着を Lean で証明した。帰着先が IL に入らないことは文献の定理に依拠する。Lean の定理にはこの前提を明記した。

| 命題 | 展開形式 | 値共有形式 | 根拠 |
|---|---|---|---|
| 元の入力と解決済み構文木を復元できる | 成立 | 成立 | Lean |
| 全文書の言語は MCFL である | 偽 | 偽 | Lean |
| 全文書の言語が IL なら三重コピーも IL である | 成立 | 成立 | Lean |
| 全文書の言語は IL である | 偽 | 偽 | Lean の帰着と文献 [2–5] |
| 同じ参照を3回使う第2節の正則制限は IL である | 偽 | 真、CFG で生成可能 | 左は帰着と文献、右は Lean |

中心定理は `CM/Whole.lean` の `CM.Whole.results` と `CM.Whole.both_not_indexed_of_triple` にある。主要定理の型を Lean で表示した結果は同梱の `results/history/whole-statements.txt` にある。以下で短縮した定理名は原則として `CM.Whole` の下にある。

## 1. 対象とする言語

`CM.parse` を $P$ とする。$P$ はすべての入力文字列に対して解決済みの `Document` を一つ返す。文字列の集合だけを問うと答えは $\Sigma^*$ になる。解析結果を含めたグラフに対して、次の言語を定義する。

$$
G_E=\{E(s,P(s))\mid s\in\Sigma^*\}.
$$

- 展開形式 $E$ は `encode` である。入力文字、木の構造タグ、木の文字データをそれぞれ別の記号とし、入力の後ろに木を先行順で連結する。各フィールドの終端は文字と区別する。整数は全単射二進法で表す。見出しのレベル、リスト開始番号、tightness、コードの情報文字列、画像、リンク、改行など、木のすべてのフィールドを保持する。
- 値共有形式 $S$ は `Sharing.write` である。入力から先勝ちの参照定義表を作る。URL とタイトルの組が表にあれば、対応するキー $k$ を使い `(k, "")` を格納する。表にない組は `(url, "!" ++ title)` とする。定義表と同じ値を持つ直接リンクも共有する。元の入力は両形式とも正規化前のまま残す。

`mem_alphabet` が有限アルファベットを、`project` が入力の文字射影を保証する。`decode_iff` と `Sharing.read_iff` は任意の語について復号の成功と符号化の像への所属が同値であることを示す。展開形式の復号はパーサに依存しない。値共有形式の復号は入力からブロックの定義表を再構成し、インラインの解析を再実行せずに木を復元する。

`encoded_iff` と `Sharing.encoded_iff` は、任意の $s,d$ について $E(s,d)\in G_E$ および $S(s,d)\in G_S$ がそれぞれ `CM.Parses s d` と同値であることを示す。`Analysis.check_iff` は展開形式の所属判定器の正当性を、`Analysis.graph_iff` は復号と構文導出による特徴づけを与える。単に復号可能な語には、入力と一致しない木も含まれる。

## 2. 展開形式から三重コピーを取り出す

一種類の括弧の Dyck 言語 $D_1$ を $D\to\varepsilon\mid\mathtt{(}D\mathtt{)}D$ で定義する。次の図式で $w$ は任意の括弧列であり、平衡性を仮定しない。2行目は空行で、最終行に改行は付けない。

```text
[x]: p〈w〉

[x] [x] [x]
```

山括弧を含む部分全体を $w$ で置き換える。固定の `p` は $w=\varepsilon$ の場合にもリンク先を非空にする。

1. $w\in D_1$ なら、最初の行は定義となる。残りは3個のリンクを持つ1段落であり、各リンク先は `p` に $w$ を連結したものになる。
2. $w\notin D_1$ なら、閉じ括弧の過剰で読み残しが生じるか、開き括弧が閉じられない。定義が成立せず、2段落が残る。

`refDef_eq`、`consumeDefs_eq`、`Triplicate.parse_yes`、`Triplicate.parse_no` は、文字列の処理、ブロックの構成、インラインの解決を通じてこの二分を証明する。`dyck_iff` と `dyck_prefix_iff` は帰納的文法、カウンタ、接頭辞条件を対応させる。

正則言語 $R$ は上記の入力テンプレートと、木が単一段落という条件だけを検査する。準同型 $h$ は入力とタグを消去し、木の中の括弧だけを保存し、2個の空白を区切り記号 `#` に写す。したがって

$$
h(G_E\cap R)=T,\qquad
T=\{w\mathbin{\#}w\mathbin{\#}w\mid w\in D_1\}.
$$

例えば `[x]: p(())` の例では像は `(())#(())#(())` となり、空の括弧列の像は `##` となる。有限状態の検査には、平衡性や3個の文字列の一致を一切要求していない。これらはパーサの計算の帰結である。

`projection_eq` がこの等式の両方向を証明し、`indexed_implies_triple` が正則言語との交差と準同型像に関する閉包性を適用する。`Exposure.indexed_implies_triple` は入力射影、単一段落の正則検査、この族での出力射影という3条件を満たす他の符号化にも適用できる。

### 文献から使用する定理

Engelfriet と Skyum の三重コピー定理によると、$T\in\mathrm{IL}$ ならば $D_1\in\mathrm{EDT0L}$ が従う。Rozoy の結果から $D_1\notin\mathrm{EDT0L}$ が分かる。この推論は [4] の第1節にあり、[5] の Example 7 には上と同じ $T$ が明示されている。よって $T\notin\mathrm{IL}$ であり、対偶から $G_E\notin\mathrm{IL}$ を得る。

Lean では `copies` が $T$ を表す。文献の結果を追加公理として導入していない。次の引数 `external` が未形式化の部分のすべてを明示している。

```lean
theorem not_indexed_of_triple (external : ¬ Indexed copies) : ¬ Indexed language :=
  fun h => external (indexed_implies_triple h)
```

`no_program_of_triple` は、同じ前提の下で、既存の保守拡張 DSL の単一項によって $G_E$ を生成することもできないと示す。保守性そのものと矛盾は生じない。項を作る前の段階で、DSL の表現力を超える出力操作を要求していたためである。

## 3. 値共有が変えるもの

第2節の入力では、3個のリンク先をすべてキー `x` に置換できる。共有後の木は固定される。`Sharing.slice_iff` により、$G_S\cap R$ は次の3規則の文法と一致する。$H$ は固定の入力接頭辞、$F$ は残りの固定入力と木の符号である。

$$
A\to H D F,\qquad D\to\varepsilon,\qquad D\to\mathtt{(}D\mathtt{)}D.
$$

`SharedSlice.grammar` は添字を一度も操作しない IG である。`SharedSlice.restore_exact` と `SharedSlice.image_iff` はこの制限上での復元が正確なことを示す。復号が一般の有限状態変換であるという主張は含まれない。

### 直接リンクを2個置くと何が起きるか

値の一致で共有する方式には、別の制限がある。次の $w,u,v$ は独立な括弧列とする。山括弧 `〈 〉` はメタ記法であり、ASCII の `< >` は実際の入力に含む。

```text
[x]: p〈w〉

[x](<p〈u〉>)[x](<p〈v〉>)
```

定義の成否は $w$ の平衡性で決まる。直接リンクの宛先は ASCII の山括弧で囲んであるため、$u,v$ は平衡である必要がない。共有後の木が「表示文字が `x` で、格納された宛先がともにキー `x` である2リンクだけの段落」と一致するかを検査する。これは固定語との一致なので正則である。`Direct.selected_iff` が与える必要十分条件は

$$
w\in D_1\quad\land\quad u=w\quad\land\quad v=w.
$$

実際に、$w$ が平衡ならば定義は1個である。`Direct.pointer_iff` により、明示した宛先がそのキーで表されることと値の一致が同値になる。$w$ が不平衡ならば、段落数の段階で検査に失敗する。

後続の操作は入力への射影、固定の構文括弧を区別する文字写像の逆像、正則テンプレートとの交差、準同型による $w\#u\#v$ の抽出である。`Direct.reduce` がこれらの操作で IL が保たれることを証明する。`Direct.image_eq` により像は再び $T$ と一致する。したがって `Direct.indexed_implies_triple` と文献の定理から $G_S\notin\mathrm{IL}$ を得る。

この議論には **同じ値を持つ直接リンクも共有する** という条件が効いている。元の記法が参照リンクのときだけキーを保持し、直接リンクを常にリテラルのまま残す方式には適用できない。その方式の全文書の IL 所属はここでは未判定である。

## 4. 非 MCFL 性を独立に証明する

三重コピー言語 $T$ は 3-MCFL である。`CM/Whole/DyckMCFL.lean` では、$D$ が3成分を同期して構成する文法を実装した。

$$
\begin{aligned}
D(\varepsilon,\varepsilon,\varepsilon)&\leftarrow \\
D((x_1)y_1,(x_2)y_2,(x_3)y_3)&\leftarrow
D(x_1,x_2,x_3),D(y_1,y_2,y_3),\\
A(x_1\#x_2\#x_3)&\leftarrow D(x_1,x_2,x_3).
\end{aligned}
$$

第2規則の各成分の内側の括弧は終端記号である。各変数は出力に一度ずつ出現する。`TripleGrammar.generates_iff` と `TripleGrammar.arities` が生成言語と成分数を保証する。したがって第2節の帰着先の非 IL 性だけで、元の言語の非 MCFL 性を結論することはできない。

そこで、次の形の入力だけを考える。各行の末尾には LF がある。

- 先頭行にチルダが $n\ge 3$ 個ある。
- その後に $k$ 行あり、各行にはチルダが $m_1,\ldots,m_k$ 個ある。空行も許す。
- 最終行に `x` が1個ある。

先頭のコードブロックの本文に `x` が含まれる必要十分条件は、すべての $i$ について $m_i<n$ である。`Fence.exact_query` と `Sharing.observes` は、この条件に対応する木の観測を有限状態だけで行えることを示す。構文木の全体を検査する必要はない。

入力部分を読む重み付き有限オートマトンにより、二つの重み

$$
a=n+k,\qquad b=\sum_{i=1}^k m_i
$$

を求める。$a$ を固定すると $b\le k(n-1)$ なので $b$ は有界である。もし全文書が MCFL ならば、`Lower.Observer.bounded` より、すべての受理語に対して $b\le K(a+1)$ となる共通の定数 $K$ が存在する。一方、$k=n$ とし各 $m_i=n-1$ とすれば、$a=2n$ かつ $b=n(n-1)$ となり、矛盾する。

`not_mcfl` と `Sharing.not_mcfl` がこの証明を完結する。`not_conventional` と `Sharing.not_conventional` は変数の削除を許す通常の線形 MCFG の定義についても同じ結論を与える。有限状態の観測器と重み付きオートマトンの積を取るため、MCFL の一般的な閉包定理を前提に加える必要もない。

## 5. 強調・参照・順序付き選択

この3機構の処理を、入力に対する正しさと、各中間表現を検査する文法とに分けた。各段階で何が既に与えられているかが証明の範囲を決める。

| 機構 | 検査に与えるもの | 証明した内容 |
|---|---|---|
| 強調の反復照合 | 開閉の役割が決まった区切り記号列と、他のノードを表す記号 | `Emphasis.checked_iff` が IG の生成語と全操作列の一致を示す。`checked_inlines` が実際のスキャナ出力での受理と解決結果を保証する。 |
| 定義の抽出と参照解決 | 文書のブロックと、参照の候補ごとのキー | `References.blocks_eq` が入れ子内を含む定義列と先勝ちの表を復元する。`Deferred.parses_iff` がキー存在情報による構文選択を特徴づけ、`Deferred.parse_eq` が値を後で埋めた結果の全入力一致を示す。 |
| 順序付き選択 | 実際の入力上の位置と候補ごとの試行結果 | `Priority.accepted_unique` が未解決の角括弧を追跡して最初に成功する遷移列を一意に決める。`Priority.execute_iff` が証明書による再生と対応する。`Opening.opening_eq` はブロック開始時の10種類の判定を行の11個の真偽値とモードで表す。 |

強調では、証明用の添字スタックに残り幅の単位ごとに1セル置く。最も近い適合する開始記号を探索し、1個または2個を消費して続行する。見つからない場合にはスタックを複製した枝で不在を確認する。元の幅の3を法とする剰余も検査する。実行用のパーサは幅を整数のまま扱う。

参照では、定義が後ろに現れる場合や重複する場合、検索が失敗する場合も含めて、実際に発生した照会を有限の存在情報と突き合わせる。正規化前のラベル長が999文字以下なので、キーの取り得る値は有限である。URL とタイトルを複製する操作は `Deferred.finish` に残る。ここが第2節で利用した箇所である。

`Analysis.inline_iff` は順序付き選択を通った経路の最終状態を強調の入力として使う。`Analysis.derives_iff` と `analysis_iff` は、文書全体についてこの導出関係と、参照を遅延評価する関係とがいずれも既存の構文意味論に一致することを保証する。これらの同値性から「元の入力とすべての中間情報の整合性を単一の IG で検査できる」とは導けない。

## 6. 実装・再現・限界

`CM/Whole.lean` が入口である。実行時の文法は `CM/PageRules.lean` と `CM/SpanIG.lean` に置いた。通常の HTML 変換は従来の `PageIG.parse` と証明書検査を通る。研究用の符号列は定理が対象とする全域関数 `CM.parse` から生成する。`PageIG.parse` は失敗を表せる実装であり、全入力で常に成功して `CM.parse` と一致するという定理はここでは主張しない。

```sh
lake build
sh scripts/check.sh
printf '[x]: p(())\n\n[x] [x] [x]' | .lake/build/bin/cm --syntax
printf '[x]: p(())\n\n[x] [x] [x]' | .lake/build/bin/cm --shared-syntax
printf '[x]: p(())\n\n[x](<p(())>)[x](<p(())>)' | .lake/build/bin/cm --shared-syntax
```

CLI の JSON 配列は有限アルファベットの列を表示する。`s:` が原文の文字、`c:` が木に記録された文字、`t:` が構造タグを表す。JSON のエスケープやメタデータは言語のアルファベットに含まれない。

### 検査結果

- CommonMark 0.31.2 の公式652例で HTML が完全一致し、属性文法との AST の差は0件だった。検査した規則適用数はブロック24,000回、インライン19,124回。追加の7,715入力でも両パーサの AST が一致した。
- 両符号化とも652例の往復検査を通過した。展開形式で壊した符号列1,304件、構文木だけを変更した符号列652件をすべて拒否した。
- 長さ9以下のすべての括弧列1,023件で、平衡23件と不平衡1,000件を区別した。直接リンクの試験では各列の長さを3以下とする3,375組のうち条件を満たしたのは2組だった。両方の入力族で深さ128も調べた。
- 強調は左右に各1,001個の星を持つ入力で strong 500回と emph 1回を確認した。参照先の遅延評価を公式例に適用し、すべての AST と HTML が一致した。
- `test/Audit.lean` から288宣言の依存公理を検査した。検査対象で許可したのは `propext`、`Classical.choice`、`Quot.sound` だけである。明示した引数は依存公理一覧に現れないため、定理の型も参照されたい。

### 実行時間

直前の版 `308b93e` と同じブロック243規則、インライン175規則を使用する。`cm --rules` の出力をバイト単位で照合した。CPU を1個に固定し、各バイナリを1回ずつ予熱した後、起動順を交互に入れ替えて `--jsonl` で計測した。すべての出力を公式 HTML と照合した。各行は1プロセス当たりの CPU 時間の中央値である。

| 試行 | 処理文書数 | 直前の版 | 今回 | 変化 |
|---|---:|---:|---:|---:|
| 11組、各5巡 | 3,260 | 0.706418秒 | 0.743750秒 | +5.3% |
| 21組、各7巡 | 4,564 | 0.963129秒 | 0.930956秒 | −3.3% |

両計測の全試行は `results/history/whole-benchmark.txt` と `results/history/whole-benchmark-long.txt` に収録した。測定間のばらつきが大きく、速度の変化の方向は確定できない。通常の HTML 変換では新しい符号化や証明用の操作列を構築しない。`--shared-syntax` は各宛先についてキーのリストを探索するため、参照定義が多いと追加コストが生じる。

直前の実行ファイルを `$BASE` に指定すると、Linux で同じ試験を再現できる。下記の CPU 番号は実行環境に合わせて選ぶ。

```sh
taskset -c 2 python3 scripts/bench_extensions.py --baseline "$BASE" --pairs 11 --cycles 5
taskset -c 2 python3 scripts/bench_extensions.py --baseline "$BASE" --pairs 21 --cycles 7
```

### 結論の適用範囲

正式な対象は同梱の Lean 文法 `CM.Parses` である。公式例への適合性は実験で確認した。仕様書の自然言語による全規則との同値性は証明していない。また、[1] はリンク先の括弧に実装上の深さ制限を設けることを許す。深さに定数上限があれば、この制限で現れる Dyck 言語は正則になる。ここでの非 IL 性の論証を、そのような実装や任意の可逆符号化へ一律に適用することはできない。

## 参考文献

1. John MacFarlane. [CommonMark Spec 0.31.2, §6.3 Links](https://spec.commonmark.org/0.31.2/#link-destination). 2024.
2. Joost Engelfriet and Sven Skyum. [Copying Theorems](https://doi.org/10.1016/0020-0190(76)90086-7). Information Processing Letters, 1976.
3. Brigitte Rozoy. [The Dyck language D′₁∗ is not generated by any matrix grammar of finite index](https://doi.org/10.1016/0890-5401(87)90012-5). Information and Computation 74, 64–89, 1987.
4. Makoto Kanazawa and Sylvain Salvati. [The Copying Power of Well-Nested Multiple Context-Free Grammars](https://makotokanazawa.ws.hosei.ac.jp/publications/copying_splncs.pdf#page=2), p. 2.
5. Oscar H. Ibarra and Ian McQuillan. [Techniques for Showing the Decidability of the Boundedness Problem of Language Acceptors](https://arxiv.org/pdf/2405.08988#page=8), Example 7, p. 8.

SPDX-License-Identifier: GPL-3.0-or-later
