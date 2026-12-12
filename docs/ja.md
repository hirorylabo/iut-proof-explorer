# IUT Proof Explorer 日本語ガイド

[English](../.github/README.md) · [研究記録](../RESEARCH.md) · [未解決問題](../OPEN_PROBLEMS.md) · [リリースノート](../RELEASE_NOTES.md)

図つきの説明は [フロントページの日本語](../.github/README.md#日本語) と [技術文書の日本語](../README.md#日本語) にあります。

IUT Proof Explorer は、宇宙際タイヒミュラー理論（IUT）の一部を Lean 4 で調べる独立した研究プロジェクトです。[LANA の形式化](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a)を土台に、対数体積の二つの評価の差が、許す自己同型の範囲によってどう変わるかを調べています。

## 何が分かったか

この形式化の任意の初期 Θ データ `D` について、次の二つを Lean で証明しています。

| 許す自己同型 | 結論 | 証明 |
|---|---|---|
| 上流のモデルが採用した広い族 `tensorAut` | 差は正 | [`gap_pos`](../Iut/WallEquiv/Ind2Orbit.lean#L1624-L1628) |
| 各因子の対数殻の開部分格子をすべて保つ族 | この族で計算した差はゼロ | [`gapOpenStable_eq_zero`](../Iut/WallEquiv/Ind2Fidelity.lean#L299-L301) |

計算に使う族が異なるので、二つの結論は両立します。[局所項の計算と出典](https://github.com/lana-agents/iut/issues/2)も参照してください。

**残る問題** は、原論文の `Ism` の作用を、このモデルの各因子でどう表すかです。[問題8(c)](../OPEN_PROBLEMS.md#p8)の手順3までに、有限拡大体上での `ℚ_p` 線形性を示しました。手順4の `IsmFactorStatement` と、そこから期待される `GapIsmStatement` は、[命題を定義した段階](../Iut/WallEquiv/IsmStatements.lean)です。[別の研究で固定座標を使った結果との比較](../prior-art/reviews.md#p8-fixed-ism)を整理しています。

**ABC 予想について**、上流から継承した[定理](../Comparator/Solution.lean)は `Iut.Cor312VariantHolds → _root_.ABC` という条件付きの含意です。[系3.12の変種](../Iut/Cor312/Statement.lean)は仮定です。このリポジトリではその仮定、一般の `Wall`・`Wall.SSIneq`、ABC 予想は未証明です。IUT 全体の検証も完了していません。

## 手元で確かめる

Git、[elan](https://github.com/leanprover/elan)、Python 3、curl、tar、zstd を用意します。初回はダウンロード約2 GB、空き容量12 GiB（Lean 未導入なら16 GiB）が目安です。Git で取得したプロジェクトのルートで実行します。配布用の Git bundle から始める場合は、先に `git clone iut-proof-explorer-2026-12-12.bundle iut-proof-explorer` を実行し、`cd iut-proof-explorer` で移動してください。

```sh
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

最後に `PASS` が出て、`.lake/setup/record.md` の両定理に `[propext, Classical.choice, Quot.sound]` と表示されることを確認します。ビルドが必要なら上の設定では停止します。[小さな動作例とソースからの検証手順](../README.md#run-a-small-example-or-contribute-a-lemma)もあります。

配布済みのコンパイル結果を復元する際はハッシュを照合します。Lean のカーネルによる再検査は行われません。ベータ版が固定する Lean `v4.32.0` には[後の版で修正された既知の問題](https://github.com/leanprover/lean4/issues/14576)があります。[検証の範囲](../RELEASE_NOTES.md#known-limitations)を確認してください。

## 参加する

- **文献を照合する**　論文の該当箇所と Lean の宣言名を添えて、[出典や説明の修正](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=3-correction.yml)を提案できます。
- **再現結果を共有する**　[再現報告](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=4-report.yml)に実行記録を添えます。失敗時のログに個人情報が含まれていないか確認してください。
- **補題や反例に取り組む**　[先行研究](../PRIOR_ART.md)と[過去の試行](../attempts/README.md)を確認し、[対象を一つ予約](../CONTRIBUTING.md#claim-a-target)します。予約は最後の進捗報告から72時間有効です。AI エージェントを使う場合も同じ検証を行います。

[Apache-2.0](../LICENSE) · [著作権と変更点](../NOTICE) · [引用情報](../CITATION.cff) · [原論文へのリンク](../references/README.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)
