# 数学形式化プロジェクトに学ぶ、協力者の受け入れと成果の配布

2026-12-05 調査。IUT Proof Explorer の初回 Release には、実行できる小さな例、担当できる研究課題、その版で検証した数学的な主張を載せる。この3点には別々の先例がある。とくに参考になるのは、教材の最初のモジュールだけを準備する Mathematics in Lean、担当の交代を記録する Imperial FLT、論文の版をタグに固定する Equational Theories である。[初回Releaseについての合意案](ContributorReleaseDecision.md)・[試行の初案と計測値](ContributorReleasePilot.md)

対象は、複数人で数学を形式化する5件と、同じ Lean エコシステムで導入・教材・配布を扱う3件。参加ガイドは運用方針、Issue・マージ済みPRは実施例、Release の添付一覧はそのタグで実際に取得できる成果物の根拠とした。各プロジェクトで初参加者の所要時間や継続率を測定した調査ではない。

| 現場で決めたいこと | 参照例 | IUTで小さく試せる形 |
|---|---|---|
| 初回に何をビルドするか | Mathematics in Lean、Natural Number Game | 実在する1ファイル、期待する結果、次の1編集 |
| 誰がどの課題を進めるか | Imperial FLT、Formal Conjectures | 元Issueに着手・返却・対応PRを残す |
| どの部分なら着手できるか | Sphere Eversion | 命題・証明それぞれの前提が揃っているかを課題に表示 |
| 反例や条件付きの結果をどう伝えるか | Equational Theories、PFR | 人が読める説明を、仮定付きのLean宣言と結ぶ |
| タグに何を添付するか | Equational Theories、Imperial FLT、ProofWidgets4 | 論文・研究時点の固定、閲覧用データ、開発用資産を用途に応じて選ぶ |

## 共同研究の5事例

### 1. Equational Theories — 反例が成立する範囲をPRに残す

PR #244 は、ある方程式から別の方程式への含意について、**すべての有限モデルで成立し、無限モデルに反例がある**ことを示した例。レビューでは人が読める証明を blueprint に加え、対応する Lean 宣言へリンクするよう求められた。参加ガイドでは担当の取得・返却に加え、計算機で生成した証明には再現用ソースと説明を求めている。IUTでも、反例を受け付ける際に「どのモデルで成立するか」「どの仮定を使ったか」「どこで再現できるか」を一緒に残せる。[PR #244 の実際のレビュー](https://github.com/teorth/equational_theories/pull/244)・[参加ガイド](https://github.com/teorth/equational_theories/blob/14cf5e235384d0aea262b8580892a783100b3daf/CONTRIBUTING.md)

`arxiv_v2` は論文第2版を提出したコミットを示す Release。このタグの添付一覧は GitHub 自動生成のソース2形式だった。研究結果を後から照合する目的なら、タグと出典の対応だけでも役に立つ。[Release 本文](https://github.com/teorth/equational_theories/releases/tag/arxiv_v2)・[実際の添付一覧](https://github.com/teorth/equational_theories/releases/expanded_assets/arxiv_v2)

### 2. Imperial FLT — 担当交代を1件のIssueで追える

Issue #258 には証明の見通しと blueprint へのリンクがあり、最初の参加者による `claim`、担当への割当、`disclaim`、別の参加者による再着手までが残る。ガイドでは元Issueに `propose #PR番号` と書いてPRを紐付ける。レビューを申請するときは、そのPRに `awaiting-review` と書く。IUTの少数の課題なら、着手・中断時の到達点・PR番号を手で記入するだけで同じ情報を引き継げる。[Issue #258 の履歴](https://github.com/ImperialCollegeLondon/FLT/issues/258)・[参加ガイド](https://github.com/ImperialCollegeLondon/FLT/blob/9b206551518fab091d7c5170fece4e0f414646cc/CONTRIBUTING.md)

配布も用途で変えている。`v4.35.0` にあるのはソース2形式。一方、`api-docs-latest` には生成済みの `api-docs.tar.gz` があり、blueprint の公開処理がそれを取得する。IUTでも監査結果を検索用に再利用できる。過去の結果を引用する場合は、対象SHAの入った資産を固定タグに添付するのが適する。[版タグの添付](https://github.com/ImperialCollegeLondon/FLT/releases/expanded_assets/v4.35.0)・[文書用の添付](https://github.com/ImperialCollegeLondon/FLT/releases/expanded_assets/api-docs-latest)・[取得するワークフロー](https://github.com/ImperialCollegeLondon/FLT/blob/9b206551518fab091d7c5170fece4e0f414646cc/.github/workflows/blueprint.yml#L94-L125)

### 3. Sphere Eversion — 命題の準備と証明の準備を見分ける

公開された依存図には、命題の形式化に着手できる、証明に着手できる、命題を形式化した、証明した、先行する結果も形式化した、という異なる状態がある。本文と Lean 宣言への導線もある。主証明が完成したプロジェクトの設計例である。IUTでは初めから全体図を整備せず、募集する課題に「命題の所在」「既に使える補題」「証明の未解決部分」を載せるところから始められる。[依存図と凡例](https://leanprover-community.github.io/sphere-eversion/blueprint/dep_graph_document.html)・[プロジェクトの履歴](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/README.md)

### 4. PFR — 代表定理の使い方と公理を読者が照合できる

公開ページは3文献の代表6定理を特定し、Challenge、Solution、比較する宣言の一覧、文献との対応・制約を結び付ける。`Examples.lean` では具体的な仮定から定理を使う例に続けて、`#guard_msgs` と `#print axioms` で期待する公理表示を検査する。IUTには既に同種の台帳と Comparator がある。Release に代表宣言を載せるときは、その型・仮定・出典を既存の正本へリンクできる。[成果の案内](https://teorth.github.io/pfr/)・[実行可能な例](https://github.com/teorth/pfr/blob/33488bffbe72da5f8939701e89d1ccc0d6954ce6/PFR/Examples.lean#L13-L31)・[対応を記録する YAML](https://github.com/teorth/pfr/blob/33488bffbe72da5f8939701e89d1ccc0d6954ce6/formalization.yaml)

### 5. Formal Conjectures — 数学者が課題を見つけ、命題の正確さにも貢献できる

分野別の Issue、マイルストーン、初心者向け課題、未割当の予想を入口にし、参加者が元Issueで担当を申し出る。新しい問題の提案には文献と正確な非形式的記述を求める。IUTでも Lean の実装に進む前に、文献の箇所・数学的な仮定・Leanの対象の対応をレビューする仕事を提示できる。Formal Conjectures の主目的は予想の**命題**の収集であり、IUTにおける証明完了の判定にはこのリポジトリの監査基準を使う。[貢献の種類と選び方](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/CONTRIBUTING.md)

## 教材・配布から借りる3事例

### 6. Mathematics in Lean — 最初に開くファイルまで環境側で用意する

教材の各節と実行可能な Lean ファイルを対応させ、ローカル環境と Codespaces の両方を案内する。確認した devcontainer は4 CPU・16 GBを要求し、作成時に Mathlib キャッシュを取得して `lake build +MIL.Common` を実行する。教材の全モジュールを初回ビルドの対象にしない。IUTの入門キットでも、最初に必要な依存、開くファイル、成功時の宣言名を指定できる。[教材の README](https://github.com/leanprover-community/mathematics_in_lean/blob/cff01285931648054c4fe6817baed0ccd45c0372/README.md)・[devcontainer の実設定](https://github.com/leanprover-community/mathematics_in_lean/blob/cff01285931648054c4fe6817baed0ccd45c0372/.devcontainer/devcontainer.json)

### 7. Natural Number Game — 初回の「何を変えればよいか」を具体化する

チュートリアルを8段階に分け、最初の課題に等式の目標、使う tactic `rfl`、ヒント、成功メッセージを一緒に置く。IUTでは、既証明の例に「最初に変える1行」と「正しく変えられたことを示す出力」を添えるだけで試せる。研究課題では、未解決部分と既に確定した練習結果を明記する。[8段階の構成](https://github.com/leanprover-community/NNG4/blob/e32d568da864ea82931023609f6f9fff833e7db5/Game/Levels/Tutorial.lean)・[最初の課題のソース](https://github.com/leanprover-community/NNG4/blob/e32d568da864ea82931023609f6f9fff833e7db5/Game/Levels/Tutorial/L01rfl.lean)

### 8. ProofWidgets4 — 配布方法を変えた理由まで記録する

`v0.0.83` の実資産には `ProofWidgets4.tar.gz` がある。`v0.0.95` の変更記録は、ビルド済み JavaScript をリポジトリに同梱して Lake のクラウド取得への依存を解消したと説明する。`v0.0.104` の添付一覧はソース2形式だった。IUTで応用するなら、小さな入門ソースはタグに同梱し、環境ごとに大きく異なる開発資産は復元効果を測れたものから Release に添付する。[旧版の添付](https://github.com/leanprover-community/ProofWidgets4/releases/expanded_assets/v0.0.83)・[変更理由](https://github.com/leanprover-community/ProofWidgets4/blob/5ba14dbfd751c6cabd0e00ec7e483dbb058a4d1a/RELEASES.md)・[後続版の添付](https://github.com/leanprover-community/ProofWidgets4/releases/expanded_assets/v0.0.104)
