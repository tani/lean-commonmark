# CommonMark のための型付き IG 拡張と消去定理

**Lean 4.19.0　CommonMark 0.31.2　GPL-3.0-or-later**

規則を読む人には、先読み、優先順位、属性の制約をそのまま見せたい。一方、言語クラスを議論する際には、それらを純粋な Aho 型 Indexed Grammar（IG）で実現できる根拠が必要になる。この二つの目的を、実行する定義と、その意味を保存する文法の存在証明に分けた。

## 1　何を証明したか

`CM/Extensions.lean` の `CM.IG.Program T` は終端の型 `T` を添字に持ち、`p.denotes` は語に関する命題である。`CM/Ext/Language.lean` で `Indexed L` を次の形に定義した。

$$
\exists N,F,\ \exists G:\mathrm{Grammar}(N,F,T),\
  \forall w,\quad G.\mathrm{Generates}(w) \leftrightarrow L(w).
$$

`G` の規則は有限リストで、コピー・プッシュ・ポップの3形式しかない。記号の型自体が無限でも、文法に出現する記号は有限である。文法は入力語を受け取る前に一つ選ぶ。有限の試験集合や探索深度には依存しない。

- `Program.conservative` は任意の `p : Program T` について `Indexed p.denotes` を証明する。
- `Program.expressivity` は `(∃ p : Program T, ∀ w, p.denotes w ↔ L w) ↔ Indexed L` を証明する。逆向きには `Program.base` が元の文法をそのまま埋め込む。
- 個々の消去定理は、拡張側の帰納的導出や語に課した条件を、変換先の生成関係と双方向に結ぶ。拡張の受理をコンパイラの出力で定義してはいない。

ここでの保守性は**弱生成能力の保存**である。特定の文法に制約を加えればその文法の生成言語は狭まりうる。導出木の同型性、曖昧性の保存、HTML 変換のグラフの IG 所属性は、いずれも別の命題である。

## 2　読み方と使い方

`import CM.Extensions` で汎用 DSL が入り、`import CM.Ext.CommonMark` で実際の文法との対応が入る。次の例では、規則とスタックの状態が要求するときだけ、残りの入力が HTML の6候補のどれかで始まることを検査する。

```lean
import CM.Ext.CommonMark

open CM CM.IG

def insideTag {N F Q : Type} (g : Grammar N F Char)
    (mode : Look.DFA Q F) (needsTag : Rule N F Char → Q → Bool) :
    Program Char :=
  .joint g mode fun r q =>
    if needsTag r q then Lex.htmlWinner.map Option.isSome
    else Probe.const true

example {N F Q : Type} (g : Grammar N F Char)
    (m : Look.DFA Q F) (test : Rule N F Char → Q → Bool) :
    Indexed (insideTag g m test).denotes :=
  (insideTag g m test).conservative
```

この例が検査するのは開始位置だけである。字句が消費した末尾まで指定したい場合には、候補位置に `none` を置き、元の各文字を `some c` とする。検査後に `Option.toList` で境界記号だけを消す。

```lean
def atCut (p : Program (Option Char)) : Program Char :=
  (p.filter (PEG.Boundary.probe Lex.htmlExpr)).emit Option.toList

example (p : Program (Option Char)) (xs : Chars) :
    (atCut p).denotes xs ↔
      ∃ u z, xs = u ++ z ∧ p.denotes (PEG.Boundary.mark u z) ∧
        rawHtml xs = some (String.mk u,z) :=
  Lex.htmlAt_iff p xs
```

例えば `<a>λ` の直後に入力が終わるとき、`<a>` と `λ` の間に置いた境界だけがこの HTML 規則に合う。境界の左右に関する追加の構文制約は `p` に書ける。上の二つのコード片は続けて Lean で型検査できる。

## 3　型に現れる制約と消去の原理

| 機構 | 使用できる情報 | 純粋 IG への変換と主要定理 |
|---|---|---|
| `rewrite` | 固定の接頭辞 $p$ を $q$ に置換する。$p=q$ で非破壊検査 | $A[p\sigma]\to\alpha[q\sigma]$ を $2+\lvert p\rvert+\lvert q\rvert$ 個の規則に展開する。`StackExt.Grammar.derives_iff`、`compile_size` |
| `attributes` | 非終端別の有限な継承属性と合成属性。親子・兄弟の間の局所制約 | 非終端を依存対 $(A,i,s)$ に細分し、条件を満たす規則だけを残す。`Attr.compile_iff` |
| `inspect` | 現在のスタック全体を底から読む有限オートマトン | プッシュ時に直前の状態を添字に保存し、ポップ時に復元する。`StackTest.compile_iff` |
| `guarded` | 規則ごとに異なる正則な接尾辞テスト | 有限個のテストを積にまとめ、各非終端に開始・終了の境界状態を付ける。`Guard.indexed` |
| `joint` | 規則とスタック状態で接尾辞テストを選ぶ | 同じ導出の同じ節点で両方を照合する。`Combined.compile_iff`、`Combined.indexed` |
| `filter` | 語全体の正則条件 | 語の右端から得た状態で開始規則を制限する。`Indexed.filter` |
| `preimage` | 有限な元の文字集合と一文字ごとの分類 | 終端を逆像に属する文字の候補に展開する。`Classes.compile_iff` |
| `emit` | 終端ごとに固定した任意の語。空語を含む | 右辺の終端を置換する。`Hom.compile_iff` |

最初の5機構は規則名や添字を参照するので、対象となる規則を与えて使う。後ろの3機構は任意の `Program` に繰り返し適用できる。`Program.refs` は `filter` から定義した派生演算である。任意の二つの IG 言語の共通部分に対する閉包性は使わない。

`Attr.Signature` には全属性値を覆うリストとその被覆証明を要求した。局所方程式は関係として解釈するため、評価順序の仮定や解の一意性を要しない。`Attr.unrestricted_iff` では、各非終端に属性値を選べるとき、制約をすべて許せば元の言語に戻る。任意の全域出力関数は `Program.renders` に渡せる。`output_erasure` は出力を存在量化すると受理条件が元に戻ることを示す。出力を再び受理判定へ渡す演算は用意していない。

## 4　先読み・順序付き選択・貪欲性

`Probe T X` は実行関数 `List T → X` と、有限状態で同じ観測を返せるという証明を組にする。観測先 `X` が `String` のように無限でも、固定したプローブの像は有限となる。証明は実行時に消去される。

規則の生成部分が $w$、後続部分が $z$ のとき、左端でのテストは $wz$ を読む。子の右側にある兄弟も $z$ に入る。したがって、空語を生成する子が後続の文字を調べることもできる。`Probe.first_iff` は先行するすべてのテストが失敗し、当該テストが成功するという `Winner` の推論規則との同値を示す。選んだ後の IG 展開が失敗しても次の候補には移らない。

字句式内部の `PEG.alt p q` は、左の式 `p` 自体が失敗したときだけ `q` を試す。例えば `("a" / "ab") EOF` は `ab` に失敗する。`"a"` の成功後に EOF が失敗しても `"ab"` を試さない。また `"a"* "a"` は `a` の列だけからなる語では失敗する。反復の一致を後から短くはしない。

`PEG.Finite.machine` はこのプロジェクトの再帰呼び出しを持たない字句式すべてを対象とする。成否を1ビットに潰すと連接の右側をどこから評価すべきか分からない。そこで、任意の有限観測 $v$ に対し次の三つを区別する。

1. 失敗
2. 長さゼロの成功
3. 正の長さの成功と、残った真の接尾辞 $z$ の観測 $v(z)$

連接では後半の観測を前半に渡す。反復では真の接尾辞での計算結果だけを参照し、長さゼロの成功で停止する。これで `Probe.after` が得られる。さらに境界記号の直前だけで真となる観測を渡すと、`PEG.Boundary.indexed` により、貪欲に選ばれた**正確な終了位置**を検査してから記号を消去できる。境界記号は元の字句式から見えず、否定先読みも元の文字列に対して動く。

## 5　CommonMark への適用範囲

| 対象 | Lean で示した対応 | 前提・残る部分 |
|---|---|---|
| HTML | `Lex.html_projections`、`Lex.htmlAt_indexed`。開始タグ、終了タグ、コメント、処理命令、宣言、CDATA の順序と一致範囲 | 対象は字句としての HTML。ブロックの全終了条件を含めていない |
| Setext と水平線 | `Look.Dash.opening_eq`。段落継続の可否と32状態で競合を解く | 先頭がハイフン、左端から始まりコンテナの欠落がない論理行。両条件が偽なら残りの規則に渡す |
| フェンスとコードスパン | `Examples.fence_complement`、`tick_complement`。幅を比較する正の導出で否定を置き換える | 前者は対象のフェンス文字、後者は正の長さのバッククォート列に限る |
| リストの字下げ | `StackExt.marker_width`、`Indent.view_prefix_iff`。マーカー幅は1〜17列。深さに上限を置かず、タブと余分な字下げも扱う | 認識済みのリスト項目からなる経路で、空白の後に非空白文字が続く行。引用との混在や遅延継続の決定は別に残る |
| 括弧を含む裸のリンク先 | `BareIG.bare_iff`、`domain_iff`。深さ無制限の括弧とバックスラッシュを扱い、開始位置から消費した範囲と残部を単一の IG で生成 | URL の復号は消費範囲から計算する |
| 参照ラベル | `ExtRefs.Labels.peek_exact`。先頭1001文字で成否・正規化キー・消費幅が決まる | 999文字は正規化前の上限。展開する Unicode 正規化の像の有限性を使う |
| 参照の解決 | `ExtRefs.Marked.indexed` は固定環境で完全・省略・短縮参照を検査。`Program.refs_indexed` は全定義を通じた先勝ち、前方参照、不在の表明も扱う | 前者では閉じ括弧の候補位置、後者では定義・照会イベント列を与える。任意長の URL やタイトルの複製は含めない |
| 強調 | `ExtDelim.compatible_eq`、`pair_eq`、`nearest_intersect_iff`、`unmatched_intersect_iff`。72通りの要約と、候補位置付きの3状態・不在判定の2状態の機械 | 有効な区切り列での局所判定。`scan_reduce_valid` は実行器での有効性を保証する。繰り返しの全履歴を生成する定理は未証明 |

強調の要約は記号種、元の幅の3による剰余、残幅の0・1・2以上、開閉の2ビットからなる。残幅2と3は同じ要約値「2以上」を持つが、1を引くと1と2に分かれる。`no_clip_subtraction` は残幅の切り詰め値だけを使って減算を更新する関数が存在しないことを証明する。この反例は、その有限化の方法に限ったものである。

実行用の `PageIG` と `SpanIG` は、文字クラスを実際の Unicode 文字に戻した IG に埋め込める。`block_embedding` と `span_embedding` が示す向きは**解析成功から IG 導出へ**である。任意のホスト言語の述語、任意の非終端の失敗を試す演算、文書全体の候補探索と属性再生を `Program` へ翻訳する定理は置いていない。したがって、すべての標準 AST を選び出す関係についての上界は未確定である。

## 6　実行と再現

`CM/Ext/Runtime.lean` の `Table.check_eq` は任意の語と規則列について、索引付きの証明書検査と従来の全走査が同じ Bool を返すことを示す。ハッシュ値で候補を絞り、元の規則との厳密な比較を残す。衝突がないという仮定は不要である。コンパイラが証明のために扱う Unicode 全域や参照環境の列挙はパーサの実行経路に入らない。

```sh
sh scripts/check.sh
python3 scripts/spec_details.py > /tmp/commonmark-details.jsonl
cmp results/spec-details.jsonl /tmp/commonmark-details.jsonl
```

公式652例の HTML はすべて完全一致し、比較用の属性文法との AST 差分は0件だった。ブロック24,000回、インライン19,124回の規則適用を検査した。旧版 `fda1d88` と `--rules` の出力はバイト単位で一致した。追加試験は拡張51件、PEG 12,372項目、HTML 7件、ラベル・参照13件である。`scripts/audit.py` は172宣言の公理依存を照合し、`propext`、`Classical.choice`、`Quot.sound` 以外を検出すれば失敗する。

旧版の実行ファイルを別の場所にビルドしてから、同一環境で両版を比較できる。Git 履歴のあるチェックアウトでは次の手順を使う。

```sh
git worktree add --detach ../cm-baseline fda1d88
(cd ../cm-baseline && lake build cm)
lake build cm
python3 scripts/bench_extensions.py --baseline ../cm-baseline/.lake/build/bin/cm
```

`cm --jsonl` の1プロセスに652例を3巡分投入し、全出力を毎回照合した。各版1回のウォームアップ後、先に実行する版を交互に入れ替えた9組の中央値を示す。プロセス起動と JSON 入出力を含む。

| 1,956文書当たり | 旧版 | 今回 | 変化 |
|---|---:|---:|---:|
| CPU 時間 | 0.778576 秒 | 0.343095 秒 | −55.9% |
| 経過時間 | 0.785671 秒 | 0.344321 秒 | −56.2% |

測定値はこの環境と入力集合に限られる。大きな単一文書や最悪時の計算量についての結論は導いていない。全試行は `results/history/extension-benchmark.txt` に保存した。
