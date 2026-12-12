# 最初の協力者向け Release の試行案

2026-12-05 の初案と計測記録。初号の入口・返却方法・配布物については、これを基に[CodexとOpusがまとめた合意案](ContributorReleaseDecision.md)を参照。先例と一次資料は[類似8プロジェクトの調査](ContributorProjectSurvey.md)にまとめた。

## 初案で想定した3通りの参加目的

| 参加者の目的 | 初号に載せるもの | 成功をどう確かめるか |
|---|---|---|
| まず動かしてみたい | タグ固定の小さな Lean / Mathlib プロジェクト、平均の2定理、最初に開くファイル、実行コマンド | 本人の環境で2宣言名と公理表示を確認し、下記の1行を試せる |
| 数学や文献のレビューで協力したい | 出典・仮定・宣言・対象モデルを並べた課題カード、検索できる監査結果 | 読者が該当宣言を特定し、仮定や出典に関する指摘を元Issueへ返せる |
| Lean の研究に参加したい | 着手可能な課題、必要な親モジュール、対象タグ、担当とPRの入口 | 1モジュールを変更・再コンパイルでき、査読者が対象SHAと検査結果を照合できる |

入門例は `Iut4Sec1.average_range_sum` と `Iut4Sec1.average_range_sq_sum`。1から n までの整数の平均と、それらの平方の平均を扱う。元ファイルは1,511バイトで、Mathlib だけを import する。対象コミットは `3a4a042c7242e8ea64f96c1c2b90e672441b0f3c`。手元では Lean 4.32.0 と展開済みの Mathlib・その依存を使い、Iut・LANA を読み込み先から外して2定理を検査した。公理表示はいずれも `[propext, Classical.choice, Quot.sound]`、M1で38.32秒だった。新規端末でツールチェーンと Mathlib を取得する時間は未測定。[元の例と著作権表示](../Iut4Sec1/Combinatorics/RangeAverages.lean)

教材の末尾で試す1行は `#check Iut4Sec1.average_range_sum 3 (by decide)`。成功すると、1・2・3の平均が (3 + 1) / 2 に等しいという型が表示される。続いて `3` を `4` に変え、表示の中の範囲と右辺を見比べる。リリースには実際の GitHub の取得先とタグを記載する。初案の時点では Quick Start が別ホストと例示用ファイルを参照していた。現在は GitHub 上の研究ブランチと実在するファイルを案内している。[現在の実行手順](../README.md#run-a-small-example-or-contribute-a-lemma)

## 課題カードの記入例

次は既存の Problem 1 から作れる**文献・仮定レビュー**の案。研究テーマの採否や一般の場合の証明は別の判断になる。[問題の正本](../OPEN_PROBLEMS.md)・[関連する Lean 定義と補題](../Iut/WallEquiv/VcI.lean)

| 項目 | カードに書く内容 |
|---|---|
| 最初の作業 | `Iut.LocalConstruct.ShellExcessAdditive` の主張と、左辺の値を計算する補題 `shellExcess_eq_tame` の仮定（すべての場所が p の上にある、p が奇数、各分岐指数が p − 2 以下）を並べる。IUT IV, Proposition 1.4(iii) の該当箇所と照合する |
| 提出できるもの | 原文の箇所・Lean宣言・必要な仮定の3列の対応表。特定の素数や分岐条件で一般化が止まるなら、その条件と根拠を添える |
| 読者の確認方法 | リリースの固定タグから両宣言を開き、対応表の各条件が型または参照先に現れるか照合する。正式に研究へ進むときは `./scripts/prior_art_check.sh --topic P1` と既存結果を確認する |
| 担当と返却 | 元Issueに着手を一言残す。中断時は「確認済みの条件・未解決の一点・次に読む箇所」を残して担当を返す。PRを開いたら同じIssueにリンクする |
| 採用時の記録 | 文献との対応確認、特定のモデルでの反例、Leanで監査済みの定理のどれに該当するかを明記する。証明のPRには仮定・公理・残る問題を記録する |

まずは入門、文献レビュー、Lean実装の各1件を手で案内する。Issue には担当中・引き継ぎ可・レビュー待ちが分かる表示を付ける。件数が増えて担当衝突やレビュー滞留が観測されたら、自動割当や依存図を検討する。[既存の投稿・査読基準](../CONTRIBUTING.md)

## Release に入れるものと追加の判断

- **初号に載せる案。** 入門ソースとライセンス、課題へのリンク、検証したコミットと環境、宣言別の公理一覧。既存の成功ログから `Iut` の32,791宣言の名前・公理を抽出したTSVは、gzipレベル9で168,390バイトだった。表示には「配布元が検査した記録」と明記する。代表的な条件付き含意 `Iut.abc_of_cor312Variant` には仮定 `Iut.Cor312VariantHolds` を併記し、モデル内の結果にはそのモデル名を示す。[文献・適用範囲の台帳](../formalization.yaml)・[Comparator の設定](../Comparator/config.json)
- **別端末で復元してから載せる案。** Mac arm64 の本体およびLANA 15依存の `lib/lean`・`ir` の通常ファイルを、`*.setup.json` を除き `tar.zst` にすると、本体254.9 MiB、依存881.7 MiBだった。Lean・Mathlibの転送量は別。調べた `.trace` 3,717件すべてにマシン固有のホームパスが含まれていた。汎用パスで生成し、別のユーザー・パスの新規 checkout でアーカイブの整合性、再コンパイル件数、実際の編集と公理監査を確かめる。Linux版はLinuxで同じ手順を検証する。[ローカルのビルド・復元計画](LocalBuildAcceleration.md)
- **需要を見て追加する案。** 端末へのインストールで参加が止まる場合は、まず入門キットだけを開く Codespaces を試す。Linux での起動と対象SHAを検査し、所要時間と費用を記録する。全環境の prebuild は利用頻度と保管負担から判断できる。[Codespaces prebuild の仕様](https://docs.github.com/en/codespaces/prebuilding-your-codespaces/about-github-codespaces-prebuilds)

GitHub側は調査時点で Private、Release は0件。初回は読取権限のある協力者を想定する。Gitタグ、完全なコミットSHA、Lean版、依存revision、対象OS・CPU、容量・ダイジェスト、監査結果を draft で照合する。immutable release を採用する場合は固定したい情報自体を資産として添付し、必要な資産を揃えてから発行する。公開範囲やCI方式の変更は別途判断する。[Release の権限と容量](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases)・[配布物の検証](https://docs.github.com/en/code-security/how-tos/secure-your-supply-chain/secure-your-dependencies/verify-release-integrity)

## 次版へ残す観察

初参加者には、最初に開いたリンク、環境の準備時間、最初の定理を検査する時間、成功した宣言名、止まった箇所、選んだ課題を記録してもらう。人数・OS・Mathlibキャッシュの有無を添え、初回取得と準備済みの測定を別々に載せる。管理者は戻ってきたIssueやPRから、次の人が作業を引き継げたかも確かめる。これが、次版で教材を直すか、開発キットを追加するかの判断材料になる。
