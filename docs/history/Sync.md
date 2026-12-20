# CommonMark の文字同期注釈と有限個の IL の共通部分

Lean 4.19.0、CommonMark 0.31.2。以下の定理名は特記しない限り `CM.Sync` に属する。

## 何が証明できたか

原文の各 Unicode スカラーに有限アルファベットの注釈を一つ付ける。既存のパーサーが選ぶ注釈の集合を $L$ とする。すべての原文に正準注釈がちょうど一つあり、復元した構文木は参照解決の前後で既存のパーサーと一致する。**$L$ は IL にも MCFL にも属さない。$L$ が有限個の IL の共通部分であるかは未解決である。**

ここで IL は有限の Aho 型 indexed grammar が生成する言語、MCFL は本リポジトリの `MCFG` により生成される言語を指す。通常の線形化文法からの変換については `CM.Whole.Lower.Conventional.mcfl` を参照。原文だけの言語はすべての文字列であり、非所属の対象は原文に注釈を付けた言語である。

| 言語 | 有限個の IL の交差 | 非 IL | 非 MCFL | Lean |
|---|---|---|---|---|
| 正準な同期注釈 $L$ | 未証明 | 証明済み | 証明済み | `classification` |
| 語彙値と参照キーを消した構造射影 | 未証明 | 証明済み | 証明済み | `shape_separation` |
| 再解析なしで復元できる正準注釈に限定 | 未証明 | 証明済み | 証明済み | `direct_separation` |
| 全入力で定義された 1 ビットの観測 $B$ | 2 個 | 証明済み | 証明済み | `Stage.separation` |
| 同じ文字・注釈アルファベット上の構造と制御の検査 $G$ | 3 個で十分 | 証明済み | 証明済み | `Grammar.separation` |

$L \subsetneq G$ も証明した。$G$ の上界から $L$ の上界を導くことはできない。$B$ は正準な注釈から読み取れるが、木全体を指定しない。

## 1　原文位置と木の順序を分ける

たとえば原文 `*a*` を三つのセルに変換する。原文の列だけを読むと元の文字列が得られる。

| 原文位置 | 文字 | 役割 |
|---|---|---|
| 0 | `*` | `emphOpen` |
| 1 | `a` | `text` |
| 2 | `*` | `emphClose` |

木の形は `para(emph(text))` である。木の先行順の記号列を左から最大 32 記号ずつ同じセル列に載せる。この例では木全体が第 0 セルのパケットに入り、残り二つは空である。原文の位置には役割が対応し、パケットの境界と部分木の境界には一致を要求しない。

[Role.lean](../../CM/Sync/Role.lean) は既存の位置情報から 38 種の役割を求める。`roles_allowed` は見出し、引用、リスト、リンクの閉じ記号など 8 種の役割について文字との必要条件を証明する。各区間が常に仕様どおりの位置を指すという独立の証明は含まない。

[Document.lean](../../CM/Sync/Document.lean) のセルは原文の 1 文字、役割、再解析フラグ、有界パケットからなる。`alphabet` はこれらの有限性を与える。文字数はバイト数や書記素クラスタ数ではない。正規化前の CR と LF、NUL もそれぞれ保持する。`aligned`、`length_eq`、`source_eq`、`unique` が三つの列の位置合わせ、長さ、原文復元、一意性を保証する。

- `shapeLanguage` のパケットにはノードの種別と開閉だけを残す。原文は一度だけ現れる。語彙値、URL、参照キーは入らない。[Skeleton.lean](../../CM/Sync/Skeleton.lean) の `recover` は任意の木の輪郭から第一子・次兄弟表現の木を復元する。`read_shape` はその復元が正準注釈上で成功する条件を述べる。
- `language` のパケットには未解決の構文木と、重複も含めた順序付き参照定義を復元する補助情報がある。復号済みの文字列などが原文と重なる場合がある。原文の各位置は一度だけ記録するが、この補助列まで含めた文字値の一回性は主張しない。

## 2　復元と検証の違い

[TreeBase.lean](../../CM/Sync/TreeBase.lean) の `TreeCodec.roundtrip` は任意の未解決の文書 $d$ について `decode (encode d) = some d` を証明する。`decode_iff` は成功した入力が正準符号であることも保証する。復号器は原文も CommonMark パーサーも参照しない。

文字同期列では $n$ 文字の容量を $32n$ 記号とした。`direct_iff` は原文に依存しない直接復元の成功と容量条件の同値を示す。容量を超えると、全セルに明示的な再解析フラグを置き、`direct` は失敗する。`readTree` はこの場合だけ原文から `Surface.parse` を呼ぶ。切り詰めた木を成功結果として返すことはない。全入力で容量内に収まることは未証明である。

| 使う定理 | 全入力での結論 |
|---|---|
| `read_annotate` | 再解析を含めて参照解決前の `Surface.parse` と一致 |
| `reconstruct_eq` | 参照を解決した後は `CM.parse` と一致 |
| `parses_iff` | 既存の解析関係 `CM.Parses` と復元結果が同値 |
| `html_eq` | 描画結果が `CM.toHtml` と一致 |
| `check_iff` | 原文と照合する検証器が成功する条件は正準性と木の一致 |

`direct` の成功だけでは、原文に対して正しい木であることは分からない。`check` は原文から正準符号を計算し直して照合する。これらの定理は既存の実行可能な解析器に対する同値性であり、自然言語で書かれた仕様からの完全性証明とは区別する。

## 3　有限交差の証明

[Meet.lean](../../CM/Sync/Meet.lean) の `CM.IG.FiniteMeet` は、入力に関係なく固定された有限リスト $L_1,\ldots,L_k$ の存在を要求する。各 $L_i$ は通常の IG の言語で、すべてが同じ終端語を読む。枝ごとに異なる補助列を推測して、最後にそれらを同一視する操作は使わない。

### 二つの観測

[Stage.lean](../../CM/Sync/Stage.lean) は互いに交わらない二つの正則な原文の形を [Templates.lean](../../CM/Sync/Templates.lean) で識別する。

1. 段落プログラムでは、単独の `*` または `_` のテキスト葉や、リンク・画像が残らないかを調べる。強調記号の対応と、角括弧の個数・ゼロ検査を別々の IG が検査する。正の原文判定は各 12 規則、真偽をすべての文字に付ける場合は各 61 規則である。失敗を表す文法も明示的に作った。IL の補集合閉性を仮定しない。
2. フェンスでは、チルダ $n\ge3$ 個の開始行、長さ $m_1,\ldots,m_r$ のチルダ行、最後の `x` 行を読む。各行の末尾に LF がある。全文書がコードブロック一つになる条件は $\forall i,\ m_i<n$ である。正負両方を [Fence.lean](../../CM/Sync/Fence.lean) の一つの IG が記述する。
3. どちらでもない原文では一律に偽を記す。空入力の注釈は空語である。

この真偽を各文字に付けた言語 $B$ は、二つの IL の交差である。`observe_shape` は構造射影から同じビット列を計算できることを示す。$B$ のビットを完全な注釈の中に書き込んで非所属を作り込む必要はない。

### 全文書で使う三つの文法

[CM/Sync.lean](../../CM/Sync.lean) の `Grammar.factors` は次の交差を記述する。

$$
G=G_{\rm structure}\cap G_{\rm emphasis}\cap G_{\rm brackets}.
$$

- $G_{\rm structure}$ は [Outline.lean](../../CM/Sync/Outline.lean) の木の形、[Layout.lean](../../CM/Sync/Layout.lean) のパケット境界、文字と役割の局所条件を検査する。木では開閉の種別に加え、ブロック列・インライン列・項目列・子なしを区別する。`Outline.valid_iff` の逆向きは許容された輪郭から実際の抽象構文木を構成する。
- 後ろ二つは、構造射影から有限状態で読み取った観測と原文上の判定が一致することを検査する。[Control.lean](../../CM/Sync/Control.lean) は真と偽それぞれの逆像を相補的な正則条件で制限してから和集合を取る。この構成では共通部分の外で補助ビットを消去しない。

[Trace.lean](../../CM/Sync/Trace.lean) はさらに、各セルからスタック操作の有限列を読む検査を任意有限個、同じ入力に対して課すための一般定理 `Trace.finiteMeet` を与える。

### 非所属が両方とも残る理由

正の段落プログラムでは `TreeCodec.short_machine` により 1 文字あたり平均 6 記号以下、正のフェンス列では `TreeCodec.short_fence` により平均 2 記号以下である。いずれも入力長に上限はない。したがって正例はすべて直接復号でき、再解析フラグはどちらの観測でも拒否できる。

[Lower.lean](../../CM/Sync/Lower.lean) の `lower` は、正例をすべて含み、かつこの観測が原文に一致する任意の言語へ二つの下界を移す。非 IL 性には既存の段落プログラムの非所属証明を用いる。非 MCFL 性にはフェンス列での加法的な計数を用いる。開始長と候補行数の和を固定すると本文中のチルダ総数の上限は有限だが、一様な線形上限は存在しない。下界は語彙値や再解析の計算能力に依存しない。

## 4　正準性に残る条件

`Grammar.strict` の反例は原文 `\.z` にすべて `text` の役割と空の木を付けた語である。木もパケットの配置もそれ自体は整合する。段落の禁止ノードもないので $G$ が受理する。しかし既存のパーサーは一つの段落を返す。したがってこの語は $L$ に入らない。

[Boundary.lean](../../CM/Sync/Boundary.lean) と `Grammar.exact_iff` は次を証明する。

$$
L=G\cap\mathrm{ownership}\cap\mathrm{treeChoice}.
$$

- `ownership` は、すべての文字の役割が実際に選択された区間と一致する条件である。
- `treeChoice` は、容量内なら復号した木と定義表が解析結果と一致し、容量外なら再解析が指定される条件である。

逆方向には、記号列と長さからパケット境界が一意に定まる `Layout.packed_iff` と、三つの列から元の語が一意に定まる `tracks_injective` を用いた。二条件はいまも解析器を参照する。`Grammar.of_choices` は両条件にそれぞれ有限交差の証明が得られた場合の十分条件である。$G$ の反例は、別の有限個の IG で $L$ を記述できる可能性を否定しない。

## 5　再現方法

~~~sh
lake build
printf '%s' '*a*' | .lake/build/bin/cmsync
printf '%s' '*a*' | .lake/build/bin/cmsync --full
printf '%s' '*a*' | .lake/build/bin/cmsync --tree
printf '%s' '*a*' | .lake/build/bin/cmsync --direct-html
sh scripts/check.sh
~~~

`cmsync` は標準入力に原文を受け取る。既定出力は文字と役割、`--full` はパケットと再解析フラグを含む JSON である。`--tree` は未解決の木、`--html` は復元後の HTML、`--direct-html` は直接復号限定の HTML を出力する。各 JSONL モードでは入力 1 行につき JSON 文字列 1 個を与える。

- [全検査の記録](../../results/history/sync-check.txt) と [依存公理](../../results/axioms.txt) を参照。CommonMark 652 例で木、構造射影、HTML が一致した。公式例の 14,818 スカラーに対し、1 文書ごとの総符号数を原文長で割った最大値は 5.50 だった。652 例で再解析は発生しなかった。
- [文法の実行試験](../../test/SyncIG.lean) は段落 171 件、フェンス 72 件を検査し、生成に成功した証明書を再検査する。深さ制限付き探索の失敗だけを非所属の証拠とはしない。上の文法同値性と非所属の証明に探索の上限はない。
- [既存の実行ファイルの比較](../../results/history/sync-identity.txt) では `cm`、`surface`、`cm --rules` が保存していたビルドとバイト単位で一致した。新しい注釈を使う場合の費用は別に測定した。[3 周](../../results/history/sync-benchmark.txt) と [20 周](../../results/history/sync-benchmark-long.txt) の各 9 組を掲載した。短い測定は変動が大きい。20 周時の CPU 時間中央値は `surface --html-jsonl` で 0.718 秒、注釈の作成と復号を行う `cmsync --direct-html-jsonl` で 1.784 秒だった。

~~~sh
python3 scripts/bench_extensions.py --sync --cycles 20 \
  --baseline .lake/build/bin/surface --candidate .lake/build/bin/cmsync
~~~

SPDX-License-Identifier: GPL-3.0-or-later
