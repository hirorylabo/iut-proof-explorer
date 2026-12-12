# ローカル反復の高速化計画：Lake artifact cache・Lake リモートキャッシュ・lean-lsp-mcp

**2026-12-12 実測。** 12月9日に差し替えた Linux 版成果物を、M1（16 GiB、4スレッド、Lean 導入済み）で復元した。新規 clone 後に `IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup` が229秒で成功した。依存取得156秒（並行した配布物の取得と検証34秒）、展開12秒、ビルド状態の確認10秒、2定理の再現51秒。全12,395件が最新で再ビルド0件。認証済みの1回の計測である。[検証範囲](../RESEARCH.md#beta-source-snapshot-check-2026-12-12)

## 過去の計画と記録

2026-12-05 引き継ぎ。M1 での通常作業には `./scripts/local_check.sh` を使える。基準の計測とディスク回収を終え、`claude/local-fast-loop` の `f2950c5` で全ゲートが通った。研究ブランチ `cursor/iut-unexplored-paths-1a7c` の基点 `0f5dbae` から Lean ソースに差分はない。

再開地点は Phase 2 の **同じコミットの別 worktree での復元試験**。既存の作業ツリーでのキャッシュ取り込みと小規模プロジェクトでの復元は確認済み。OCI と lean-lsp-mcp は計画段階にある。

2026-12-09 追記：新リポジトリの `main`（`0ed4b10`）を、クラウドの Linux コンテナ（Ubuntu 24.04、x86_64、4 コア、16 GiB）で新しい clone から `setup` 1 回で通した。空の elan から 2 分 24 秒で 12,395 ジョブすべてが最新になった。成果物は `0677c951` で梱包したもので、その後に変わった 5 モジュールを Lake が 36 秒で再ビルドした（Phase 6 の 6）。同じ日にリリースの成果物を `0ed4b10` のビルドに差し替え、新しい clone の `setup` は再ビルド 0 件になった（Phase 6 の 7）。

2026-12-06 追記：Phase 6 で、新しい clone を `./scripts/local_check.sh setup` 1 回で研究に入れるようにした。成果物は Linux と macOS で 1 組を共用でき、M1 の新しい clone で再ビルド 0 件まで 2 分 51 秒（ツールチェーンの導入込みで 4 分 37 秒）だった。

協力者への配布については、[類似プロジェクト8件の運用調査](ContributorProjectSurvey.md)と[初回 Release の試行案](ContributorReleasePilot.md)に、実行例・課題の引き継ぎ・復元試験の条件をまとめた。

実測機：Apple M1（4P+4E）、メモリ 16GB、arm64 ネイティブの elan toolchain。数値は実測したものだけを書き、未測定の箇所は「未測定」と明記する。

## 0. 結論

| 項目 | 判定 | 理由 |
| --- | --- | --- |
| 1. Lake のローカル artifact cache | 既存の作業ツリーへの適用は確認済み | 全ターゲットが最新のままキャッシュに成果物が追加された。新しい worktree での再利用率・所要時間・容量は未測定 |
| 2. Lake のリモートキャッシュ（S3 互換、OCI） | 条件付き Go | 公式機能で、ダウンロード時にハッシュを照合する。OS をまたいで使えるかと、無料枠 10GB に収まるかは未測定 |
| 3. lean-lsp-mcp | Go（Claude の設定変更はユーザーの承認後） | 補題を詰める内側のループを、毎回 import し直す `lake env lean` から、編集箇所以降だけを再検査する言語サーバーへ移せる |
| 冷えた全体ビルドをこの Mac で速くすること | No-Go | 実測で 6 時間 43 分かかった。強みは成果物を持ち続けられることで、冷えたビルドの速さではない。冷えたビルドは二度と払わない設計にする |
| 4. 成果物を OS をまたいで 1 組で配り、新しい clone を `setup` 1 回で研究に入れる | Go（2026-12-06、Phase 6） | x86_64 Linux の Lake が M1 のビルドの 12,390 ジョブをすべて最新と判定した。GitHub リリースから並列に取り、新しい clone で再ビルド 0 件まで 2 分 51 秒（空の elan から 4 分 37 秒）、再現報告の記録まで 3 分 41 秒（同 5 分 39 秒） |

検証の境界は変えない。キャッシュも言語サーバーも反復を速くするだけで、マージ前のゲートは今までどおり、きれいな作業ツリーでの `.orchestra/validation.sh`（`lake build --wfail`、shell lint、comparator、trust、axioms）とする。

## 1. 実測した現状（2026-12-04〜05）

| 項目 | 値 |
| --- | --- |
| 依存の clone と `lake exe cache get`（Mathlib 8,639 ファイル） | 124 秒 |
| 冷えた `lake build --wfail`（12,390 ジョブ） | 約 6 時間 43 分（62 分で中断、再開後 5 時間 40 分）。終了コード 0、警告 0 |
| 非 Mathlib のモジュール時間の合計 | 約 14.5 万秒。TemperedFundamentalGroups 862 モジュールで 5.7 万秒、Iut 756 で 4.1 万秒、CurvesJacobian 512 で 1.8 万秒 |
| 1モジュールの最長 | `TemperedFundamentalGroups…P1ThreeHom` 2,120 秒、`…P1ThreeHomSpecial` 2,019 秒、`Iut.Frobenioid.Thm24ii` 1,224 秒 |
| 並列数 | Lake の既定で Lean 8 プロセス。`LEAN_NUM_THREADS=N` で N に絞れる（小さな Lake プロジェクトで確認） |
| メモリ | swap 最大 3.3GB、圧縮メモリ最大 7.3GB、Lean 1プロセス最大 7.1GB。8 並列中は CPU の約 55% が sys（.olean の mmap のページフォルトが主因） |
| `.lake` の大きさ | 約 24GB。うち `*.setup.json` が 3,913 ファイルで 12.4GB（各モジュールの全 import の絶対パスの一覧） |
| キャッシュ対象の成果物（Mathlib とその依存を除く .olean/.ilean/.c） | 11,544 ファイル、3.68GB（LANA 依存 2.83GB、Iut 0.85GB） |
| ディスクの空き | 構築前 27GB → 完走時 4.0GB（最小 3GB）→ `*.setup.json` 削除後 17GB |

## 2. 方針（ベストプラクティス）

1. **測ってから変える。** 同じコミットで、変更の前後を同じ手順で測る。タイムアウトは失敗と書かない。
2. **設定はまず手元だけに置く。** 環境変数とユーザー単位の設定（`~/.lake/config.toml`、Claude の local scope）で試し、実測で効果が出たものだけを repo の設定や文書に入れる。LANA の依存と lakefile のビルドの意味は変えない。
3. **信頼の境界を守る。** 復元した .olean はカーネルで再検査されない。書き込めるのはこのプロジェクトのセッションだけにし、リリースや「検証済み」と書く前には、リモートキャッシュを使わずにゲートを回す。Lake 自身も、ハッシュは暗号学的に安全ではないと書いている。
4. **秘密は残さない。** OCI の PAR URL と Customer Secret Key は `~/.lake/config.toml` か環境変数にだけ置き、commit も出力もしない。Lake や curl のエラーは URL を含み得るので、ログは貼る前に伏せる。
5. **ループを3段に分ける。** 内側は言語サーバー（数秒）、中は `scripts/local_check.sh`（触ったモジュールの `lake build --wfail` と axioms）、外は `validation.sh`（節目とマージ前）。

## 3. 段階ごとの作業

### Phase 0：基準値（完走直後）

1. 冷えたビルドの確定時間、ジョブ数、ピークのメモリとディスクを記録する。
2. きれいな作業ツリーで `./scripts/cloud_ci.sh` を回し、検証したコミットと結果を記録する。
3. 温まった状態で測る：無変更の `lake build --wfail`、無変更の `local_check.sh`、末端の1ファイルにコメントだけ足したとき、下流の多いモジュールを変えたとき（再ビルドされたモジュール数も数える）。
4. 並列数の比較：ビルド済みのモジュール 16 個を固定し、`xargs -P {2,4,6,8}` で `lake env lean` を回して、壁時計時間・swap・sys の割合を比べる。ビルド状態には触れない。結果から `IUT_LEAN_THREADS` の推奨値を決める。

初回・無変更・1 ファイル変更時のビルドと全ゲートの時間を表 6 に記録する。言語サーバーとの比較は Phase 4 で測る。

16 モジュールの所要時間は 4 並列で 72・74 秒、6 並列で 85・67 秒、8 並列で 109・92 秒、2 並列で 113 秒だった。各試行で swap の使用量は増えなかった。`local_check.sh` は Apple silicon で 16 GiB 以下と検出できれば 4 を選ぶ。検出が制限される環境では `IUT_LEAN_THREADS=4` で同じ条件を指定できる。

### Phase 1：ディスクを空ける（Phase 2 より先）

`*.setup.json`（12.4GB）を削除したとき、次の手順で全ターゲットの最新判定を確認した。

1. 1モジュールの `setup.json` を退避してから消し、`lake build --no-build +<そのモジュール>` で「最新」と判定されるかを見る。続けて1パッケージ分で同じことをする。
2. 削除後に再ビルドが発生しないことを確認し、`local_check.sh prune` を追加する。`local_check.sh setup` もビルド成功後にこの処理を呼ぶ。
3. 目標は空き 15GB 以上。届かないときは Phase 2 の worktree 試験を止める。

結果（2026-12-05）：Lake は `setup.json` を Lean を起動する直前に書き、その後は読まない（`Lake/Build/Actions.lean` の `compileLeanModule`）。1モジュール、1パッケージ、全部と段階的に消し、そのたびに `lake build --no-build` で全ターゲットが最新のままだと確かめた。`.lake` は 24GB から 12GB、空きは 4.7GB から 17GB になった。`./scripts/local_check.sh prune` で同じことができる。

元に戻す方法：消したファイルは次のビルドで Lake が書き直す。退避した1ファイルは戻せる。

### Phase 2：Lake のローカル artifact cache（項目 1）

設定（まず環境変数だけで試す）：

```bash
export LAKE_ARTIFACT_CACHE=true      # 成果物を共有キャッシュへ置く
export LAKE_RESTORE_ARTIFACTS=true   # .lake/build にも hardlink で置く（lake env lean と監査スクリプトのため）
```

- キャッシュの場所は、elan があれば `~/.elan/toolchains/leanprover--lean4---v4.32.0/lake/cache`（Lake のソースで確認）。repo と同じ APFS ボリュームなので hardlink が効く。`LAKE_CACHE_DIR` を別ボリュームに向けると、hardlink できずコピーになる。
- validation.sh が設定する `XDG_CACHE_HOME=$PWD/.cache-home` は、elan がある限りこの場所を変えない。
- Lake は hardlink した手元のファイルを読み取り専用にして、キャッシュが壊れるのを防いでいる。
- キャッシュは toolchain ごとに分かれる。toolchain を上げると最初は空から始まる。

小規模な Lean プロジェクトでは、上の両設定で新しい clone に復元すると、元と先の `.olean` は同じ inode を持ち、リンク数は 3 だった。ソースを変更すると 3 モジュールがビルドされ、元の内容へ戻すと再ビルドは 0 件だった。復元設定を省いてビルドした別の clone では、後続の `lake env lean` が import 先の `.olean` を見つけられなかった。設定の意味は [Lake 公式リファレンス](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) にある。

Iut の既存の作業ツリーでも両設定を付けて `lake build --no-build --wfail` を実行した。共有キャッシュのファイル数は 19 から 75,765 に増えた。この間のボリューム全体の空き容量の減少は約 102 MiB。別 worktree で必要になるディスク容量は次の手順で測る。

1. `f2950c5` の新しい worktree を用意する。依存取得の前後、`lake exe cache get` 後、`lake build --wfail` 後に経過時間と空き容量を記録し、Iut と LANA 依存の再コンパイル件数を数える。既存の `.lake/build` はコピーしない。
2. 復元先で `lake env lean scripts/AuditIutAxioms.lean` を実行し、公理監査の終了コードと対象宣言数を記録する。

完了条件：同じコミットの2つ目の worktree で Iut と LANA 依存の再ビルドが 0、ディスクの増分が 2GB 未満、監査スクリプトが動く。
元に戻す方法：環境変数を外す。ビルドディレクトリには hardlink が残るので、そのまま使える。キャッシュはディレクトリごと消せる（`lake cache clean` は全部消すので、使う前に対象を確かめる）。

### Phase 3：Lake のリモートキャッシュ（項目 2、OCI の作業と合わせる）

OCI のスレッド（ブランチ `claude/project-thread-1pf4kp`）は、`scripts/lake_cache.sh` で tar を分割して置く方式を作っている。こちらは Lake の公式方式を比べる候補として測り、どちらを常用するかは実測で決める。

| 比べる点 | lake_cache.sh（tar） | Lake 公式（`lake cache get/put`） |
| --- | --- | --- |
| 単位 | パッケージ群をまとめた tar（圧縮、256MiB に分割） | モジュールの成果物ごと（内容ハッシュ、重複は1回だけ） |
| 2回目以降のアップロード | 全体を上書き | 変わったモジュールの分だけ |
| 取得 | 全部を落として展開 | `lake build` 中に必要な分だけ（v4.30 から） |
| 照合 | SHA-256 | Lake がダウンロード時にハッシュを照合し、合わなければ捨てる |
| 容量 | 圧縮後（未測定） | 圧縮なしで最初は約 3.68GB |

設定の形（値は秘密なので repo に書かない）：

- Lake のダウンロードは認証なしの curl なので、ダウンロード用のサービスには OCI の読み取り専用 PAR を使う。アップロードは SigV4（`LAKE_CACHE_KEY` に `ACCESS:SECRET`）なので、OCI の S3 互換エンドポイントと Customer Secret Key を使う。`~/.lake/config.toml` の `cache.defaultService` と `cache.defaultUploadService` に別々のサービスを書けるので、同じバケットと接頭辞を2つの入口から指す。
- 成果物の一覧は `lake build -o mappings.jsonl` で作り、`lake cache put mappings.jsonl --scope=<scope>` で上げる。取得は `lake cache get --scope=<scope>`。

手順：

1. まず `file://` か手元の小さな S3 互換サーバーで、put → get → `lake build` の流れを小さなパッケージで確かめる（秘密が不要）。
2. Mac（aarch64-apple-darwin）で上げた成果物を、Linux のクラウドで同じ `--scope` から使えるかを試す。.olean/.ilean/.c は OS に依存しない見込みだが未確認。使えないなら OS ごとに scope を分け、Mac 同士の復元（新しい worktree、壊れたときの戻し）だけに使う。
3. OCI では、無料枠 10GB から既存の使用量を引いた残りに収まることを、上げる前の `lake cache stage` の `du` で確かめる。

完了条件：PUT/GET の成否、ハッシュ照合、容量、新しい checkout での復元時間と冷えたビルドの時間、復元後の `lake build --wfail` で再ビルド 0、を実測する。
元に戻す方法：サービス設定を外せば、Lake は手元だけでビルドする。古い成果物があっても、入力ハッシュが合わなければ使われないので、正しさではなく時間だけの問題になる。

### Phase 4：lean-lsp-mcp（項目 3）

導入（Claude の設定を変えるので、ユーザーの承認後）：

```bash
claude mcp add lean-lsp -s local \
  -e LEAN_PROJECT_PATH="$PWD" -e LEAN_LOG_LEVEL=NONE \
  -e LEAN_MCP_DISABLED_TOOLS=lean_build \
  -- uvx lean-lsp-mcp==0.33.0
```

- 版を固定する（v0.33.0、2026-11-03）。uv はこの Mac にある（safe-chain 経由）。ripgrep もあるので `lean_local_search` が使える。
- `lean_build` は止める。全体のビルドは `local_check.sh` と validation.sh に任せ、言語サーバーと `lake build` を同時に走らせない。
- 開くファイルは1〜2個に抑える。重い Iut のファイルは Lean のワーカー1つで 2〜5GB 使い得る。`LEAN_MCP_SCRATCH_SLOTS=1`。
- 外部の検索（LeanSearch、Loogle、Hammer）は数式の語だけを送るが、回数制限がある。手元の検索を先に使う。
- REPL（`LEAN_REPL`）は `repl` を Lake の依存に足す必要があり、manifest が変わるので今回はしない。

測ること：大きなファイルの末尾の定理を1つ書き換えたとき、診断が出るまでの時間を、言語サーバーと `lake env lean` で比べる（どちらも温まった状態）。
完了条件：言語サーバーの方が速いことを実測で示し、メモリのピークを記録する。速くなければ No-Go と記録する。

### Phase 5：まとめと文書化

1. `scripts/local_check.sh` に、実測で決めた既定（`IUT_LEAN_THREADS`、artifact cache の環境変数、`prune`）を入れる。
2. CONTRIBUTING.md の「Verify fast, locally」に3段ループを英語で足す。
3. Notion の「是々非々 Handoff」と RESEARCH.md の検証記録を最小差分で更新する。
4. 通ったものだけを commit して GitHub Private へ push し、remote SHA を確かめる。

### Phase 6：新しい clone から研究と最初の貢献まで（2026-12-06）

目標は Claude Doc「M1 16 GB で研究と最初の貢献を速くする」の推奨 Q3 による。M1 16 GB で、clone から研究に入れるまで（`lake build --no-build` で再ビルド 0 件）を 10 分以内、最初の貢献（再現報告）までを 15 分以内にする。結果は、clone から再ビルド 0 件まで 2 分 51 秒（ツールチェーン導入済み）と 4 分 37 秒（空の elan から）、再現報告の記録まで 3 分 41 秒と 5 分 39 秒だった。

**1. Linux のキャッシュで M1 も再ビルド 0 件になるか：なる。** Lake 4.32 のモジュールの trace は、既定（`platformIndependent` 未設定）では OS を混ぜない（`Lake/Build/Module.lean`）。入力は依存の成果物のハッシュ、Lean の commit、ソースの内容、オプションだけで、パスも含まない。確かめるため、x86_64 Linux（colima の Ubuntu 24.04、Rosetta）の Lake 4.32.0 に、M1 の checkout（`dfe74b7`、Lean ソースは `0f5dbae` と同じ）を読み取り専用で同じ絶対パスに overlay で見せ、`lake build --no-build` を実行した。12,390 ジョブすべてが最新で、41 秒、終了 0 だった。Lake が書いたのは、mathlib と proofwidgets の `lakefile.lean` の設定 olean（設定の trace には platform が入る。配布しない）と、依存の git の index だけだった。成果物は 1 組で両方の OS に配れるので、Mac 用は作らない。

**2. 配布の速さは回線ではなく GitHub の 1 接続で決まる。** 同じ M1 で、GitHub リリースの部品（213 MiB）は 16 接続で 3.6 MiB/s、32 接続で 6.4、48 接続で 8.0、64 接続で 9.8 MiB/s だった。1 接続では 0.3〜0.5 MB/s。Cloudflare の速度試験は 1 接続で 31 MB/s、github.com からの git clone も速い。取得は範囲要求の並列にし、既定を 32 接続（GitHub の同時要求の上限 100 に余裕を残す）、範囲を 8 MiB にした。elan もツールチェーン（macOS 用 550 MB）を 1 接続で取るため、そのままでは約 30 分かかる。`scripts/lean_toolchain_fetch.py` が同じアセットを 32 接続で取り、GitHub の SHA-256 digest と照合して elan の置き場に展開する（93 秒）。

**3. 梱包。** `scripts/lake_cache_pack.py` で、`879a736` の M1 のビルド（`lake build --wfail` 終了 0、警告 0）を zstd 17 段（窓 128 MiB）で梱包した。deps 775,441,356 B（3 部品）と iut 223,469,969 B（1 部品）、計 999 MB で、M1 で約 3.5 分。PR #5 の zstd 3 段（setup.json 抜き）1,198,599,588 B より 17% 小さい。`.trace` に残るチェックアウトとホームの絶対パスは `<workspace>`・`<home>` に置き換え、`*.setup.json` と `.DS_Store` は外した。展開して数え、該当は 0 件だった。所有者名も入れていない。private リポジトリの prerelease `lake-cache` に、PR #5・#6 と同じ形式（`manifest.json` の形式 2）で置いた。アップロードは 4 並列で 62 秒。

**4. 新しい clone での実測（M1、16 GB、ほかのアプリも起動した通常の状態）。** 枝 `claude/m1-setup` を clone し、`./scripts/local_check.sh setup` を 1 回実行した。

| 段 | ツールチェーンあり（`6743c88`） | 空の elan（`6e794fc`） |
| --- | ---: | ---: |
| git clone | 2 秒 | 2 秒 |
| Lean ツールチェーン（32 接続、digest 照合、展開） | — | 92 秒 |
| `lake exe cache get`（依存 24 件の clone と Mathlib 8,639 ファイル） | 130 秒 | 133 秒 |
| 成果物 953 MiB の取得と SHA-256（上と並行、32 接続） | 148 秒（6.5 MiB/s） | 155 秒（6.2 MiB/s） |
| 取得段の壁時計 | 149 秒 | 155 秒 |
| 展開 | 11 秒 | 18 秒 |
| `lake build --no-build`（12,392 ジョブ、再ビルド 0 件） | 9 秒 | 10 秒 |
| clone から研究に入れるまで（ここまでの合計、指標 2） | **2 分 51 秒** | **4 分 37 秒** |
| 2 定理の再現（`#print axioms`、標準の 3 公理だけ） | 48 秒 | 62 秒 |
| clone から再現報告の記録ができるまで（指標 3、報告の起票は除く） | **3 分 41 秒** | **5 分 39 秒** |

レビューの指摘を直した最終 commit `4f82c10` でも、ツールチェーンありでもう一度測った。再ビルド 0 件まで 3 分 18 秒、記録まで 4 分 6 秒で、差は成果物の取得が 5.5 MiB/s と遅かった分（176 秒）だった。3 回とも、`lake build --no-build` で再ビルドは 0 件、2 定理の公理は `[propext, Classical.choice, Quot.sound]` だった。記録は `.lake/setup/record.md` に出て、そのまま Issue に貼れる。起票は `gh issue create --body-file` の 1 コマンドで、計測には含めていない（まだ起票していない）。ディスクの空きは、ツールチェーンありの回で 15 GiB から 4.7 GiB に、空の elan からの回で 17 GiB から 2.0 GiB に減った（`.lake` 12 GB、`.cache-home` 0.4 GB、ツールチェーン 2.6 GB）。これをもとに setup は、新しい clone では 12 GiB、ツールチェーンも無ければ 16 GiB の空きを確かめ、足りなければ何も取らずに止まる（`IUT_SETUP_MIN_FREE_GIB` で変えられる）。

**5. Linux での setup（x86_64 の Ubuntu 24.04 コンテナ、Rosetta、2026-12-06）。** 空の elan から、Linux 用ツールチェーン（533 MiB）を 32 接続で取って digest を照合し（155 秒）、`lake exe cache get` と、成果物 952 MiB の取得と SHA-256 の照合（182 秒、5.2 MiB/s）までは通った。展開の途中でこの Mac のディスクが尽きて止まった（VM のメモリの分、swap も増えた）。setup の誤りではないが、空きの確認を警告から「足りなければ止める」に変えた。記録の Linux 側（OS 名、CPU、メモリ）は別のコンテナで確かめた。このときは Linux での通しの時間を測れなかった（2026-12-09 に下の 6 で計測）。

**6. Linux での通し（クラウドのコンテナ、2026-12-09）。** 新リポジトリの `main`（`0ed4b10`）を新しい clone にし、`./scripts/local_check.sh setup` を 1 回実行した。機械は Ubuntu 24.04.5、x86_64（Xeon 2.30 GHz）、4 コア、16 GiB で、elan 4.5.0 を入れた直後（ツールチェーンなし）。成果物は GitHub リリース `lake-cache`（`0677c951` で梱包）から gh のログインで取った。

| 段 | 秒 |
| --- | ---: |
| git clone | 1 |
| `lake exe cache get`（依存の clone、Mathlib 8,639 ファイル、elan によるツールチェーンの導入を含む） | 89 |
| 成果物 953 MiB の取得と SHA-256（上と並行、32 接続、244 MiB/s） | 6 |
| 展開 | 8 |
| ビルドの確認（`lake build --no-build`、古い分だけ `lake build --wfail`） | 36 |
| 2 定理の再現（標準の 3 公理だけ） | 4 |
| clone から setup の PASS まで（prune と最後の `lake build --no-build` を含む） | **144**（2 分 24 秒） |

再ビルドしたのは、成果物を梱包した `0677c951` のあとに `52b72db`（PR #20）で変わった 5 モジュールだけだった（`PadicSmul` 2.4 秒、`IsmLog` 9.1 秒、`IsmStatements` 4.7 秒、`IsmLinear` 7.4 秒、`Iut` 4.0 秒）。最後の `lake build --no-build` で 12,395 ジョブすべてが最新だった。このコンテナはプロキシ経由で leanprover/lean4 の GitHub API に届かないため、`lean_toolchain_fetch.py` の先取りは降り、elan 4.5.0 が次の段でツールチェーンを releases.lean-lang.org から入れた。回線はデータセンターのもので、家庭の回線より速い（M1 では成果物の取得が 6.5 MiB/s で約 2 分半）。記録は `.lake/setup/record.md` に出て、そのまま再現報告に貼れる形だった。

**7. リリースの成果物の差し替え（2026-12-09）。** 6 の checkout（`0ed4b10`、古い成果物を復元して 5 モジュールを再ビルドしたもの）で `./scripts/cloud_ci.sh --full` が 13 分 25 秒で通った（復元した成果物を含む PASS）。そこから `scripts/lake_cache_pack.py pack` で梱包し（deps 776,532,935 B を 3 部品、iut 224,068,913 B、5 分 38 秒）、展開した 26,864 ファイルを走査した。中身は `.olean`・`.ilean`・`.c`・`.ir`・`.trace`・`.hash` だけで、実行ファイル・絶対パス・Gmail・所有者名・トークンに似た文字列は 0 件だった。クラウドのセッションからはリリースに書けない（API が 403 を返す）ので、M1 から `lake_cache_pack.py publish` で上げた（新しい 4 個を上げ、`manifest.json` を最後に差し替え、古い 4 個を消す）。タグ `lake-cache` は `0677c951` のまま。

差し替えの後、`main`（`80ab56c`、`0ed4b10` の上は文書だけ）の新しい clone で `setup` を 1 回実行した。ツールチェーンは入っている状態で、clone から PASS まで 2 分 34 秒（`lake exe cache get` 120 秒、成果物の取得と照合は並行して 8 秒）。12,395 ジョブすべてが最新で、再ビルドは 0 件だった。成果物は Linux でビルドしたもので、M1 での復元はまだ測っていない（2026-12-06 の 1 の結果から、macOS の Lake も同じ入力ハッシュを計算する）。

この数値は 2026-12-06 夕方の回線と GitHub の状態での 1 回ずつの実測で、混み具合で変わる。成果物が checkout より古いときは、Lake が変わったモジュールだけをビルドする。復元した `.olean` はカーネルで再検査されないので、マージ前のゲートは今までどおりキャッシュなしで回す。

## 4. やらないこと

| 候補 | 理由 |
| --- | --- |
| franken_lean（Lean を Rust で再実装） | カーネルが替わるので、通っても検証にならない |
| developerfred/lean-cache、tpt-lean | 出たばかり（★0〜1）で、Lake 組み込みの artifact cache とやることが重なる |
| module system への移行 | 証明だけの変更で下流が再ビルドされなくなるが、この repo と LANA 依存 15 本の大改修になる。上流とずれる |
| `lake build --old` | 下流を検査しないので、ゲートに使えない |
| LANA 依存の書き換えで重いモジュールを速くすること | 依存はピン留めした上流のまま使う |
| Rosetta 上の toolchain | arm64 ネイティブだけを使う |

## 5. リスクと対策

| リスク | 対策 |
| --- | --- |
| ディスクが尽きる（空き 4.2GB） | Phase 1 を先にやる。空きが 15GB 未満なら worktree 試験をしない |
| メモリ不足で遅くなる | Phase 0 の並列数の実測で上限を決める。言語サーバーと全体ビルドを同時に走らせない |
| 壊れた・偽の成果物を取り込む | 書き込みはこのプロジェクトのセッションだけ。リリース前はキャッシュなしでゲートを回す |
| 秘密が漏れる | 秘密は `~/.lake/config.toml` と環境変数だけ。ログを貼る前に URL を伏せる |
| OS が違うと成果物が使えない | scope を OS ごとに分ける前提で、先に小さく試す |
| toolchain を上げるとキャッシュが空になる | toolchain の更新は別の作業として、冷えたビルドを1回だけ見込む |
| セッションが終わると長いビルドが止まる | `nohup` と `caffeinate -i` で切り離して走らせ、終了コードをファイルに書く |

## 6. 計測表（埋めていく）

| 計測 | 基準（Phase 0） | artifact cache 後 | リモート復元後 |
| --- | --- | --- | --- |
| 冷えた全体ビルド | 6 時間 43 分（12,390 ジョブ、警告 0） | — | 未測定 |
| 無変更の `lake build --wfail` | 10 秒（再ビルド 0）。`local_check.sh` は差分・信頼監査のみで 1 秒 | 未測定 | 未測定 |
| 末端の `Ind2Fidelity.lean` に末尾コメントを追加 | 65.4 秒。4 並列で実際にモジュールを再コンパイルし、公開宣言 23 件の公理監査まで成功 | 未測定 | — |
| 下流の多いモジュールの変更 | `Gap.lean` の途中に1行：`local_check.sh` 53 秒、全体ビルド 113 秒（下流7本と `Iut`）。末尾のコメントだけなら下流は再ビルドされない | 未測定 | — |
| 既存の作業ツリーから共有キャッシュへ取り込み | — | 30 秒。12,390 ジョブが最新、再コンパイル 0、終了コード 0 | — |
| 2つ目の worktree の初回 `lake build` | — | 未測定 | — |
| 全ゲート `cloud_ci.sh`（温） | 13 分 53 秒（833 秒）、`f2950c5`、終了コード 0 | 未測定 | 未測定 |
| 1定理の書き換えから診断まで | `lake env lean`：未測定 | 言語サーバー：未測定 | — |
| `.lake` の大きさ / ディスクの空き | 24GB / 4.0GB → prune 後 12GB / 17GB | 未測定 | — |
| 新しい clone から再ビルド 0 件まで（`setup`、Phase 6） | — | — | 2 分 51 秒（ツールチェーンあり）、4 分 37 秒（空の elan から） |
| 新しい clone から再現報告の記録まで（Phase 6） | — | — | 3 分 41 秒（ツールチェーンあり）、5 分 39 秒（空の elan から） |
| 新しい clone から研究に入れるまで（Linux x86_64、クラウド 4 コア、`0ed4b10`） | — | — | 2 分 24 秒（空の elan から、古い成果物との差 5 モジュールの再ビルド 36 秒込み、2026-12-09） |
| 同上、成果物の差し替え後（`80ab56c`） | — | — | 2 分 34 秒（ツールチェーンあり、再ビルド 0 件、2026-12-09） |

末端モジュールの旧記録では、80 秒の試行はコンパイル後に公理監査で失敗し、34 秒の成功は修正後にビルド済みのモジュールを再検査したものだった。表の 65.4 秒は `LAKE_ARTIFACT_CACHE=false IUT_LEAN_THREADS=4 ./scripts/local_check.sh Iut/WallEquiv/Ind2Fidelity.lean` を使った再計測。計測後はソースを元のコミットと照合し、元の内容でのビルドも通した。

## 7. ユーザーの判断が要る点

1. lean-lsp-mcp を Claude の local scope に追加してよいか（Phase 4）。2026-12-06：貢献の型の PR で、リポジトリの `.mcp.json`（project scope、版は 0.33.0 に固定）に置いた。Claude Code は各自に使ってよいかを尋ねる。
2. OCI の PAR と Customer Secret Key の発行（Phase 3）。発行と保管はユーザーが行い、値はチャットに貼らない。2026-12-06：Mac の `setup` は GitHub リリースから取るので、OCI は必須ではなくなった。クラウドの `lake_cache.sh`（PR #5・#6）の保存先として残る。
3. `claude/local-fast-loop` に保存したスクリプト（`8dc00ba`）と計画（`f2950c5`）を研究ブランチへ取り込む方法を決める。（PR #4・#7 で取り込み済み）
4. Issue のフォーム（PR #16 の 1〜3 と、貢献の型の PR の 4-report）は、GitHub の既定ブランチ `main` に置かないと表示されない。研究ブランチを既定にするか、フォームを `main` にも置くかを決める。それまでは `gh issue create --body-file` で起票できる。
5. リリース `lake-cache` はリポジトリと同じく private。公開の形を決めたら、同じアセットがそのまま公開される（`setup` は gh なしの公開 URL にも対応している）。
