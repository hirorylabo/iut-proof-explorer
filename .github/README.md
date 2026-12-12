# IUT Proof Explorer

[日本語はこちら](#日本語) · [日本語ガイド](../docs/ja.md) · [Run Lean](#reproduce-the-two-results) · [Open problems](../OPEN_PROBLEMS.md) · [Research log](../RESEARCH.md) · [Release notes](../RELEASE_NOTES.md) · [Technical documentation](../README.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)

**Which local symmetries change the gap between two log-volume bounds?** IUT Proof Explorer studies this question in Lean 4. The same initial Θ-data give different answers when we change the allowed automorphisms. This fork checks the results on the types of [`lana-agents/iut`](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a).

**Beta source snapshot · 2026-12-12.** The Lean sources and dependency pins match `v0.1.0-beta`. Lean and Mathlib are pinned to `v4.32.0`. Read the [kernel and cache limitations](../RELEASE_NOTES.md#known-limitations) before interpreting a successful run.

## At a glance

> **Reading boundary.** This repository does not verify IUT. It does not prove `Cor312VariantHolds`, the general statements `Wall` and `Wall.SSIneq`, or the ABC conjecture. `gap_pos` and `gapOpenStable_eq_zero` use different automorphism families. Problem 8(c) step 4 is open. `Iut.classicalABC_of_variant` and `Iut.abc_of_cor312Variant` are conditional implications. Their recorded axioms are `propext`, `Classical.choice`, and `Quot.sound` only.

These maps are a reading aid for the claims already recorded in this repository. They do not add theorems.

### Repository map

```mermaid
flowchart TB
  subgraph inputs ["Pinned inputs"]
    leanpin["Lean 4.32.0 and Mathlib 4.32.0"]
    upstream["lana-agents/iut pinned baseline"]
    mathlibcache["Mathlib cache"]
    lakerelease["Public GitHub release lake-cache"]
  end
  subgraph repobox ["hirorylabo/iut-proof-explorer"]
    subgraph libs ["Lean 4 libraries"]
      iutlib["Iut library"]
      sec1["Iut4Sec1 library"]
      walleq["11 modules this fork added under Iut/WallEquiv"]
    end
    subgraph compbox ["Comparator"]
      challenge["Challenge declares the target statement"]
      solution["Solution proves the conditional implication"]
    end
    subgraph tooling ["Checks and records"]
      setupNode["local_check.sh setup"]
      fetchpy["lake_cache_fetch.py"]
      audits["audit_trust.sh and audit_axioms.sh"]
      pytests["Python regression tests in scripts"]
      fullgate["cloud_ci.sh full gate"]
      docrecs["Open problems research log and attempts"]
    end
  end
  leanpin -->|"pinned toolchain"| setupNode
  upstream --> iutlib
  upstream --> sec1
  mathlibcache -->|"lake exe cache get"| setupNode
  lakerelease --> fetchpy
  fetchpy -->|"SHA-256 then unpack"| setupNode
  setupNode -->|"prepares outputs for"| iutlib
  setupNode -->|"prepares outputs for"| sec1
  iutlib -->|"contains"| walleq
  iutlib --> solution
  solution <-->|"comparator pair"| challenge
  pytests -->|"exercise"| fetchpy
  pytests -->|"exercise"| setupNode
  audits -->|"gates on"| iutlib
  fullgate -->|"gates on"| iutlib
  walleq -->|"targets recorded in"| docrecs
  classDef infra fill:#f1f5f9,stroke:#475569,color:#0f172a
  classDef conditional fill:#fef3c7,stroke:#b45309,color:#78350f
  classDef tests fill:#e0e7ff,stroke:#4338ca,color:#312e81
  class leanpin,upstream,mathlibcache,lakerelease,iutlib,sec1,walleq,setupNode,fetchpy,audits,fullgate,docrecs infra
  class challenge,solution conditional
  class pytests tests
  style repobox fill:none,stroke:#64748b
  style inputs fill:none,stroke:#64748b
  style libs fill:none,stroke:#94a3b8
  style compbox fill:none,stroke:#b45309
  style tooling fill:none,stroke:#94a3b8
```

Slate is repository machinery. Amber is the Comparator pair, whose proved statement is a conditional implication. Indigo is the Python regression tests. Arrows here are build inputs, script steps, or where a declaration lives. They are not logical implications.

Lean and Mathlib stay on `v4.32.0`. The libraries `Iut` and `Iut4Sec1`, the initial Θ-data, and the conditional ABC implication come from the pinned LANA baseline. This fork adds eleven modules to `Iut/WallEquiv/`, a directory that the baseline already contains. `local_check.sh setup` fetches the Mathlib cache and the public GitHub release `lake-cache`, checks the SHA-256 manifest of `lake-cache`, and unpacks prebuilt outputs. A restored `.olean` file is not rechecked by the kernel. Python regression tests under `scripts/` exercise lake-cache fetch and setup. `cloud_ci.sh` is the full gate. The comparator config permits only `propext`, `Quot.sound`, and `Classical.choice`.

### Verification boundary

```mermaid
flowchart LR
  subgraph provedBox ["Proved in Lean"]
    direction TB
    gapPos["gap_pos under tensorAut for every InitialThetaData"]
    gapZero["gapOpenStable_eq_zero for the OpenStable family"]
    ismSteps["P8(c) steps 1 to 3 for K finite over Q_p"]
  end
  subgraph implBox ["Proved implications"]
    direction TB
    classicalAbc["classicalABC_of_variant"]
    officialAbc["abc_of_cor312Variant"]
  end
  subgraph unprovedBox ["Not proved here"]
    direction TB
    step4["P8(c) step 4 IsmFactorStatement"]
    gapIsm["GapIsmStatement"]
    variantHolds["Cor312VariantHolds"]
    wallOpen["general Wall and Wall.SSIneq"]
    abcOpen["unconditional ABC"]
    iutOpen["verification of IUT"]
  end
  subgraph modelBox ["Formal models only"]
    direction TB
    modelNames["Thm311Package MultiContainer EtaAlg LogThetaLattice"]
  end
  ismSteps -.->|"step 4 is open"| step4
  step4 -.->|"zero-gap target"| gapIsm
  gapZero -.->|"does not yet apply"| gapIsm
  variantHolds -->|"open hypothesis"| classicalAbc
  variantHolds -->|"open hypothesis"| officialAbc
  classDef proved fill:#d1fae5,stroke:#047857,color:#064e3b
  classDef conditional fill:#fef3c7,stroke:#b45309,color:#78350f
  classDef unproved fill:#fee2e2,stroke:#b91c1c,color:#7f1d1d
  classDef model fill:#e0e7ff,stroke:#4338ca,color:#312e81
  class gapPos,gapZero,ismSteps proved
  class classicalAbc,officialAbc conditional
  class step4,gapIsm,variantHolds,wallOpen,abcOpen,iutOpen unproved
  class modelNames model
  style provedBox fill:none,stroke:#047857
  style implBox fill:none,stroke:#b45309
  style unprovedBox fill:none,stroke:#b91c1c
  style modelBox fill:none,stroke:#4338ca
```

| Color | Meaning |
| --- | --- |
| Green | Proved theorem. Recorded axioms are `propext`, `Classical.choice`, and `Quot.sound` only |
| Amber | Proved implication whose hypothesis is open. Same recorded axiom list |
| Red | Not proved in this repository |
| Indigo | A named formal model, not a theorem for every genuine `D : InitialThetaData` |

In the diagram, `Q_p` means the field `ℚ_p`. A solid arrow is the open hypothesis of a proved implication. A dashed arrow is an open step, not a proof.

`gap_pos` is the positive gap for every `D : InitialThetaData` under the enlarged `tensorAut` family (`Iut/WallEquiv/Ind2Orbit.lean`). `gapOpenStable_eq_zero` is zero for the factor automorphisms that satisfy `OpenStable` (`Iut/WallEquiv/Ind2Fidelity.lean`). The two gaps use different definitions, so both statements stand. Problem 8(c) steps 1 to 3 are proved for `K` finite over `ℚ_p`. Step 4, `IsmFactorStatement`, and the zero-gap target `GapIsmStatement` are stated in `Iut/WallEquiv/IsmStatements.lean` and are open, so `gapOpenStable_eq_zero` does not yet apply to the image of (Ind2). `Iut.classicalABC_of_variant` checks only `Cor312VariantHolds → ClassicalABC`. `Iut.abc_of_cor312Variant` checks only `Cor312VariantHolds → ABC`. Results on `Thm311Package`, `MultiContainer`, `EtaAlg`, and `LogThetaLattice` concern those formal models.

### Companion repository

```mermaid
flowchart LR
  subgraph expBox ["iut-proof-explorer"]
    direction TB
    leanwork["Lean 4 proofs open statements and the Comparator"]
  end
  subgraph navBox ["abc-proof-navigator"]
    direction TB
    records["YAML claims sources and tasks"]
    iuttrack["IUT track"]
    snapshot["Offline Git snapshot check"]
  end
  records --> iuttrack
  iuttrack -->|"indexes these results"| leanwork
  snapshot -->|"checks pins and spellings"| leanwork
  classDef explorer fill:#e0e7ff,stroke:#4338ca,color:#312e81
  classDef nav fill:#f8fafc,stroke:#475569,color:#0f172a
  class leanwork explorer
  class records,iuttrack,snapshot nav
  style expBox fill:none,stroke:#4338ca
  style navBox fill:none,stroke:#475569
```

[ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator) is a separate research map of approaches to the abc conjecture. Its claims, sources, and tasks are YAML records checked with Python. It keeps a constant-bound formulation and a finite-exceptional-set formulation separate. The [IUT guide](https://github.com/hirorylabo/abc-proof-navigator/blob/main/IUT.md) indexes the two gap theorems, the open Problem 8(c) step 4, and the conditional implication in this repository, from `Cor312VariantHolds` to the finiteness formulation. The premise remains open. Navigator does not verify IUT and does not prove the abc conjecture. Its snapshot check reads committed Git objects from a pinned checkout and compares pins and declaration spellings. It does not establish types or logical dependencies. Lean work on this formalization stays in this repository. Navigator's code is Apache-2.0. Its data and documents are CC BY 4.0. Arrows in the map are indexing and that snapshot check, not a proof dependence.

### Setup workflow

```mermaid
flowchart TD
  clonePub["Clone the public repository"]
  toolsReq["Git elan Python 3 curl tar and zstd"]
  diskNeed["2 GB of downloads and 12 GiB free"]
  setupCmd["local_check.sh setup"]
  preflight["Preflight toolchain disk and tools"]
  already{"checkout already up to date"}
  parallelFetch["Fetch in parallel"]
  mathlibGet["lake exe cache get"]
  cacheFetch["lake_cache_fetch.py from release lake-cache"]
  checked["SHA-256 manifest check of lake-cache"]
  installed["Install Mathlib and unpack LANA outputs and Iut"]
  noBuild["lake build --no-build"]
  axiomPrint["Print axioms of the two gap theorems"]
  passNode["PASS with the three standard axioms"]
  haltNode["Stop before a source build"]
  clonePub --> toolsReq
  toolsReq --> diskNeed
  diskNeed --> setupCmd
  setupCmd --> preflight
  preflight --> already
  already -->|"skip download"| noBuild
  already -->|"download archives"| parallelFetch
  parallelFetch --> mathlibGet
  parallelFetch --> cacheFetch
  mathlibGet --> installed
  cacheFetch --> checked
  checked --> installed
  installed --> noBuild
  noBuild -->|"targets current"| axiomPrint
  axiomPrint --> passNode
  noBuild -->|"targets stale"| haltNode
  classDef infra fill:#f1f5f9,stroke:#475569,color:#0f172a
  classDef pass fill:#d1fae5,stroke:#047857,color:#064e3b
  classDef halt fill:#ffedd5,stroke:#c2410c,color:#7c2d12
  class clonePub,toolsReq,diskNeed,setupCmd,preflight,already,parallelFetch,mathlibGet,cacheFetch,checked,installed,noBuild,axiomPrint infra
  class passNode pass
  class haltNode halt
```

Green is a successful setup. Orange is a stop when a source build would be required, not a mathematical result. The setup box is this command:

```sh
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

Allow about 2 GB of downloads and 12 GiB of free disk, or 16 GiB if elan still has to install the pinned toolchain. On Apple silicon, use a native arm64 shell. An up-to-date checkout skips the download and still runs `lake build --no-build` and the axiom check. `lake exe cache get` installs the Mathlib cache. `lake_cache_fetch.py` checks SHA-256 and unpacks the prebuilt outputs of the LANA dependencies and `Iut` from the public release `lake-cache`. If the download fails, setup exits. If there are no prebuilt outputs for this checkout, or `lake build --no-build` finds stale targets, `IUT_SETUP_BUILD=0` stops without building. Omitting that variable allows the source build, which takes hours. When the command succeeds it prints `PASS`. `.lake/setup/record.md` names `gap_pos` and `gapOpenStable_eq_zero` and should report `[propext, Classical.choice, Quot.sound]` for each. A restored `.olean` file is not rechecked by the kernel. A kernel fix released in Lean 4.32.2 is outside this beta's verification record (`RELEASE_NOTES.md`).

## The two gap theorems

| Allowed automorphisms | Result for every `D : InitialThetaData` in the formalization | Lean proof |
| --- | --- | --- |
| The enlarged `tensorAut` family | The gap is strictly positive | [`gap_pos`](../Iut/WallEquiv/Ind2Orbit.lean#L1624-L1628) |
| Factor automorphisms that preserve each open sublattice of the log-shell | The gap for this family is zero | [`gapOpenStable_eq_zero`](../Iut/WallEquiv/Ind2Fidelity.lean#L299-L301) |

The two rows use different definitions of the gap. Toshihisa Urahigashi gave the [written calculation](https://doi.org/10.5281/zenodo.24039377) and [clarified the family it uses](https://github.com/lana-agents/iut/issues/2).

**What remains open?** For Problem 8(c), the first three steps include [`ℚ_p`-linearity](../Iut/WallEquiv/IsmLinear.lean). Step 4 asks whether the action of `Ism` induces the required automorphism of each factor. [`IsmFactorStatement` and `GapIsmStatement`](../Iut/WallEquiv/IsmStatements.lean) state the remaining targets. The zero in the second row alone does not answer this question. [Related work in fixed coordinates](../prior-art/reviews.md#p8-fixed-ism)

**Scope of the ABC result.** The [inherited proof](../Comparator/Solution.lean) `Iut.abc_of_cor312Variant` checks only `Iut.Cor312VariantHolds → _root_.ABC`. [`Iut.classicalABC_of_variant`](../Iut/MainTheorem.lean) checks only `Cor312VariantHolds → ClassicalABC`. The [variant](../Iut/Cor312/Statement.lean) is a hypothesis. This project does not verify IUT or prove that hypothesis, the general `Wall` and `Wall.SSIneq` statements, or the ABC conjecture. Results on `Thm311Package`, `MultiContainer`, `EtaAlg`, and `LogThetaLattice` concern those formal models, not every genuine `D : InitialThetaData`.

## Reproduce the two results

Use Git, [elan](https://github.com/leanprover/elan), Python 3, curl, tar and zstd. Allow about 2 GB of downloads and 12 GiB of free space, or 16 GiB if elan needs to install Lean. In a Git checkout, run

```sh
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

When the command succeeds it prints `PASS`. `.lake/setup/record.md` names both theorems and should report `[propext, Classical.choice, Quot.sound]` for each. The command stops if a build would be needed. [Setup, a smaller example and the source build](../README.md#run-a-small-example-or-contribute-a-lemma)

The beta pins Lean and Mathlib `v4.32.0`. Setup checks archive hashes and reuses compiled files. The kernel does not recheck those files. A [kernel fix in Lean 4.32.2](https://github.com/leanprover/lean4/releases/tag/v4.32.2) is outside this beta's verification record. [Verification limits](../RELEASE_NOTES.md#known-limitations)

<details>
<summary>Inspect the exact statements and axioms after setup</summary>

```sh
lake env lean --stdin <<'LEAN'
import Iut.WallEquiv.Ind2Fidelity
#check Iut.WallEquiv.gap_pos
#check Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero
#print axioms Iut.WallEquiv.gap_pos
#print axioms Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero
LEAN
```

</details>

## Contribute a review or a proof

- **Read the mathematics.** Compare [open stability](../Iut/WallEquiv/Ind2Fidelity.lean#L118-L125) with [IUT II, Example 1.8(iv)](https://ems.press/journals/prims/articles/201526) and [Minamide–Tsujimura, Theorem 7.4](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1973.pdf#page=59). A passage and the missing hypothesis make a useful [source correction](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=3-correction.yml).
- **Reproduce a result.** Include the revision and the [setup record](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=4-report.yml). Reports of failed runs help too.
- **Work on a target, with or without an AI agent.** Check [prior work](../PRIOR_ART.md) and [attempts](../attempts/README.md), then [claim one target](../CONTRIBUTING.md#claim-a-target) for 72 hours. A lemma, a counterexample or a clear account of a failed route helps the next contributor. [Agent instructions](../AGENTS.md) · [Starter prompt](../README.md#quick-start-contribute-a-lemma-in-one-agent-session)

## About this fork

This independent project adds eleven [research modules](../README.md#what-iut-proof-explorer-adds) to the LANA baseline. The initial Θ-data, IUT IV §1 library and conditional ABC implication come from upstream. The LANA Project does not maintain this fork.

[Apache-2.0](../LICENSE) · [Credits](../NOTICE) · [Citation](../CITATION.cff) · [Technical documentation](../README.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)

---

## 日本語

[English](#iut-proof-explorer) · [日本語ガイド](../docs/ja.md) · [研究記録](../RESEARCH.md) · [未解決問題](../OPEN_PROBLEMS.md) · [リリースノート](../RELEASE_NOTES.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)

IUT Proof Explorer は、宇宙際タイヒミュラー理論（IUT）の一部を Lean 4 で調べる独立した研究プロジェクトです。[LANA の形式化](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a)を土台に、対数体積の二つの評価の差が、許す自己同型の範囲によってどう変わるかを調べています。

**ベータ版のソーススナップショット · 2026-12-12。** Lean のソースと依存関係のピンは `v0.1.0-beta` に一致します。Lean と Mathlib は `v4.32.0` に固定しています。[検証の範囲](../RELEASE_NOTES.md#known-limitations)を確認してください。

> **読み方.** このリポジトリは IUT 全体を検証していません。`Cor312VariantHolds`、一般の `Wall` と `Wall.SSIneq`、ABC 予想は未証明です。`gap_pos` と `gapOpenStable_eq_zero` は、許す自己同型の族が異なります。問題8(c)の手順4は未解決です。`Iut.classicalABC_of_variant` と `Iut.abc_of_cor312Variant` は条件付きの含意です。記録されている公理は `propext`、`Classical.choice`、`Quot.sound` だけです。

図は、すでに記録されている主張を見るためのものです。新しい定理は加えていません。英語の詳しい技術文書は [ルートの README](../README.md) です。

### リポジトリの地図

```mermaid
flowchart TB
  subgraph inputs ["固定した入力"]
    leanpin["Lean 4.32.0 と Mathlib 4.32.0"]
    upstream["lana-agents/iut の固定基線"]
    mathlibcache["Mathlib キャッシュ"]
    lakerelease["公開リリース lake-cache"]
  end
  subgraph repobox ["hirorylabo/iut-proof-explorer"]
    subgraph libs ["Lean 4 のライブラリ"]
      iutlib["Iut ライブラリ"]
      sec1["Iut4Sec1 ライブラリ"]
      walleq["このフォークが Iut/WallEquiv に加えた 11 モジュール"]
    end
    subgraph compbox ["Comparator"]
      challenge["Challenge は目標の文を宣言する"]
      solution["Solution は条件付き含意を証明する"]
    end
    subgraph tooling ["検査と記録"]
      setupNode["local_check.sh setup"]
      fetchpy["lake_cache_fetch.py"]
      audits["audit_trust.sh と audit_axioms.sh"]
      pytests["scripts の Python 回帰テスト"]
      fullgate["cloud_ci.sh の全検査"]
      docrecs["未解決問題と研究記録と attempts"]
    end
  end
  leanpin -->|"固定したツールチェイン"| setupNode
  upstream --> iutlib
  upstream --> sec1
  mathlibcache -->|"lake exe cache get"| setupNode
  lakerelease --> fetchpy
  fetchpy -->|"SHA-256 を照合して展開"| setupNode
  setupNode -->|"出力を用意する"| iutlib
  setupNode -->|"出力を用意する"| sec1
  iutlib -->|"含む"| walleq
  iutlib --> solution
  solution <-->|"comparator の対"| challenge
  pytests -->|"テストする"| fetchpy
  pytests -->|"テストする"| setupNode
  audits -->|"検査の対象"| iutlib
  fullgate -->|"検査の対象"| iutlib
  walleq -->|"目標を記録する"| docrecs
  classDef infra fill:#f1f5f9,stroke:#475569,color:#0f172a
  classDef conditional fill:#fef3c7,stroke:#b45309,color:#78350f
  classDef tests fill:#e0e7ff,stroke:#4338ca,color:#312e81
  class leanpin,upstream,mathlibcache,lakerelease,iutlib,sec1,walleq,setupNode,fetchpy,audits,fullgate,docrecs infra
  class challenge,solution conditional
  class pytests tests
  style repobox fill:none,stroke:#64748b
  style inputs fill:none,stroke:#64748b
  style libs fill:none,stroke:#94a3b8
  style compbox fill:none,stroke:#b45309
  style tooling fill:none,stroke:#94a3b8
```

灰色はリポジトリの仕組み、黄色は Comparator の対、藍色は Python の回帰テストです。黄色は、証明されている文が条件付きの含意であることを示します。この図の矢印は、ビルドの入力、スクリプトの手順、宣言の場所です。論理的な含意ではありません。

`Iut` と `Iut4Sec1`、初期 Θ データ、ABC への条件付きの含意は、固定した LANA の基線から来ています。このフォークは、基線にすでにある `Iut/WallEquiv/` に 11 のモジュールを加えています。`local_check.sh setup` は Mathlib キャッシュと公開リリース `lake-cache` を取得し、`lake-cache` の SHA-256 マニフェストを照合して、コンパイル済みの出力を展開します。復元した `.olean` を Lean のカーネルは再検査しません。`scripts/` の Python 回帰テストは、lake-cache の取得と setup を検査します。`cloud_ci.sh` が全検査です。Comparator が許す公理は `propext`、`Quot.sound`、`Classical.choice` だけです。

### 検証の境界

```mermaid
flowchart LR
  subgraph provedBox ["Lean で証明済み"]
    direction TB
    gapPos["すべての初期Θデータで tensorAut の差は正"]
    gapZero["OpenStable 族の差はゼロ"]
    ismSteps["問題8(c) 手順1から3 K は Q_p の有限拡大"]
  end
  subgraph implBox ["証明された含意"]
    direction TB
    classicalAbc["classicalABC_of_variant"]
    officialAbc["abc_of_cor312Variant"]
  end
  subgraph unprovedBox ["ここでは未証明"]
    direction TB
    step4["問題8(c) 手順4 IsmFactorStatement"]
    gapIsm["GapIsmStatement"]
    variantHolds["Cor312VariantHolds"]
    wallOpen["一般の Wall と Wall.SSIneq"]
    abcOpen["無条件の ABC 予想"]
    iutOpen["IUT 全体の検証"]
  end
  subgraph modelBox ["形式モデルに限る"]
    direction TB
    modelNames["Thm311Package MultiContainer EtaAlg LogThetaLattice"]
  end
  ismSteps -.->|"手順4は未解決"| step4
  step4 -.->|"差がゼロである目標"| gapIsm
  gapZero -.->|"まだ適用できない"| gapIsm
  variantHolds -->|"未証明の仮定"| classicalAbc
  variantHolds -->|"未証明の仮定"| officialAbc
  classDef proved fill:#d1fae5,stroke:#047857,color:#064e3b
  classDef conditional fill:#fef3c7,stroke:#b45309,color:#78350f
  classDef unproved fill:#fee2e2,stroke:#b91c1c,color:#7f1d1d
  classDef model fill:#e0e7ff,stroke:#4338ca,color:#312e81
  class gapPos,gapZero,ismSteps proved
  class classicalAbc,officialAbc conditional
  class step4,gapIsm,variantHolds,wallOpen,abcOpen,iutOpen unproved
  class modelNames model
  style provedBox fill:none,stroke:#047857
  style implBox fill:none,stroke:#b45309
  style unprovedBox fill:none,stroke:#b91c1c
  style modelBox fill:none,stroke:#4338ca
```

| 色 | 意味 |
| --- | --- |
| 緑 | 証明された定理。公理は `propext`、`Classical.choice`、`Quot.sound` だけ |
| 黄 | 証明された含意。仮定は未証明。公理の記録は同じ |
| 赤 | このリポジトリでは未証明 |
| 藍 | 名前の付いた形式モデル。すべての本物の初期 Θ データ `D` についての定理ではない |

図中の `Q_p` は体 `ℚ_p` です。実線は、証明された含意の未証明の仮定です。破線は未解決の手順であり、証明ではありません。

`gap_pos` は、広い族 `tensorAut` のもとで、この形式化の任意の初期 Θ データ `D` について差が正であるという定理です（`Iut/WallEquiv/Ind2Orbit.lean`）。`gapOpenStable_eq_zero` は、対数殻の開部分格子を保つ `OpenStable` 族について、その族で計算した差がゼロであるという定理です（`Iut/WallEquiv/Ind2Fidelity.lean`）。計算に使う族が異なるので、二つの結論は両立します。問題8(c)の手順1から3は、`K` が `ℚ_p` の有限拡大である場合に証明しています。手順4の `IsmFactorStatement` と、差がゼロである目標 `GapIsmStatement` は [`Iut/WallEquiv/IsmStatements.lean`](../Iut/WallEquiv/IsmStatements.lean) で命題を定義した段階であり、未証明です。したがって `gapOpenStable_eq_zero` は (Ind2) の像にはまだ適用できません。`Iut.classicalABC_of_variant` が確かめているのは `Cor312VariantHolds → ClassicalABC` だけです。`Iut.abc_of_cor312Variant` が確かめているのは `Cor312VariantHolds → ABC` だけです。`Thm311Package`、`MultiContainer`、`EtaAlg`、`LogThetaLattice` についての結果は、それらの形式モデルに関するものです。

### 関連リポジトリ

```mermaid
flowchart LR
  subgraph expBox ["iut-proof-explorer"]
    direction TB
    leanwork["Lean 4 の証明と未解決の文と Comparator"]
  end
  subgraph navBox ["abc-proof-navigator"]
    direction TB
    records["YAML の主張と出典と課題"]
    iuttrack["IUT トラック"]
    snapshot["Git オブジェクトのオフライン照合"]
  end
  records --> iuttrack
  iuttrack -->|"結果を索引する"| leanwork
  snapshot -->|"ピンと綴りを照合する"| leanwork
  classDef explorer fill:#e0e7ff,stroke:#4338ca,color:#312e81
  classDef nav fill:#f8fafc,stroke:#475569,color:#0f172a
  class leanwork explorer
  class records,iuttrack,snapshot nav
  style expBox fill:none,stroke:#4338ca
  style navBox fill:none,stroke:#475569
```

[ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator) は、ABC 予想への取り組みをたどる、別の研究地図です。主張、出典、課題は YAML で、Python で検査します。定数を使って述べる形と、例外が有限個だと述べる形は、別の記録です。[IUT 分野の読み方](https://github.com/hirorylabo/abc-proof-navigator/blob/main/IUT.md) は、二つの差の定理、未解決の問題8(c)手順4、およびこのリポジトリの条件付きの含意を索引します。その含意は `Cor312VariantHolds` から、例外が有限個であるという定式化へ進む記録です。仮定は未解決です。Navigator は IUT 全体を検証せず、ABC 予想を証明しません。スナップショット照合は、固定したチェックアウトのコミット済み Git オブジェクトを読み、ピンと宣言の綴りを比べます。型や論理的な依存関係は決められません。この形式化の Lean の作業は、このリポジトリで行います。Navigator のコードは Apache-2.0、データと文書は CC BY 4.0 です。図の矢印は索引と照合であり、証明の依存関係ではありません。

### セットアップの流れ

```mermaid
flowchart TD
  clonePub["公開リポジトリを clone する"]
  toolsReq["Git elan Python 3 curl tar zstd"]
  diskNeed["ダウンロード約 2 GB 空き 12 GiB"]
  setupCmd["local_check.sh setup"]
  preflight["ツールチェインと空き容量の事前確認"]
  already{"チェックアウトはすでに最新"}
  parallelFetch["並列に取得する"]
  mathlibGet["lake exe cache get"]
  cacheFetch["リリース lake-cache を lake_cache_fetch.py で取得"]
  checked["lake-cache の SHA-256 マニフェスト照合"]
  installed["Mathlib の導入と LANA および Iut の展開"]
  noBuild["lake build --no-build"]
  axiomPrint["二つの差の定理の公理を表示する"]
  passNode["標準の三公理で PASS"]
  haltNode["ソースビルドの前に停止する"]
  clonePub --> toolsReq
  toolsReq --> diskNeed
  diskNeed --> setupCmd
  setupCmd --> preflight
  preflight --> already
  already -->|"取得を省く"| noBuild
  already -->|"アーカイブを取得する"| parallelFetch
  parallelFetch --> mathlibGet
  parallelFetch --> cacheFetch
  mathlibGet --> installed
  cacheFetch --> checked
  checked --> installed
  installed --> noBuild
  noBuild -->|"目標は最新"| axiomPrint
  axiomPrint --> passNode
  noBuild -->|"目標が古い"| haltNode
  classDef infra fill:#f1f5f9,stroke:#475569,color:#0f172a
  classDef pass fill:#d1fae5,stroke:#047857,color:#064e3b
  classDef halt fill:#ffedd5,stroke:#c2410c,color:#7c2d12
  class clonePub,toolsReq,diskNeed,setupCmd,preflight,already,parallelFetch,mathlibGet,cacheFetch,checked,installed,noBuild,axiomPrint infra
  class passNode pass
  class haltNode halt
```

緑は setup の成功です。橙は、ソースからのビルドが必要になるときの停止であり、数学的な結論ではありません。図の setup は次のコマンドです。

```sh
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

Git、[elan](https://github.com/leanprover/elan)、Python 3、curl、tar、zstd を用意します。初回はダウンロード約 2 GB、空き容量 12 GiB（Lean 未導入なら 16 GiB）が目安です。Apple silicon ではネイティブの arm64 シェルを使います。すでに最新のチェックアウトは取得を省き、その後も `lake build --no-build` と公理の確認を行います。`lake exe cache get` が Mathlib キャッシュを導入します。`lake_cache_fetch.py` は SHA-256 を照合し、公開リリース `lake-cache` から LANA の依存関係と `Iut` のコンパイル済み出力を展開します。取得に失敗すると setup は終了します。このチェックアウト用のコンパイル済み出力がない場合、または `lake build --no-build` が古い目標を見つけた場合、`IUT_SETUP_BUILD=0` はビルドせずに停止します。この変数を外すと、数時間かかりうるソースからのビルドを許します。成功すると `PASS` が表示されます。`.lake/setup/record.md` には `gap_pos` と `gapOpenStable_eq_zero` があり、それぞれ `[propext, Classical.choice, Quot.sound]` となることを確認します。復元した `.olean` をカーネルは再検査しません。Lean 4.32.2 で入ったカーネルの修正は、このベータ版の検証記録の外です（`RELEASE_NOTES.md`）。[小さな動作例とソースからの検証手順](../README.md#run-a-small-example-or-contribute-a-lemma)もあります。

配布用の Git bundle から始める場合は、先に `git clone iut-proof-explorer-2026-12-12.bundle iut-proof-explorer` を実行し、`cd iut-proof-explorer` で移動してください。

### 何が分かったか

この形式化の任意の初期 Θ データ `D` について、次の二つを Lean で証明しています。

| 許す自己同型 | 結論 | 証明 |
| --- | --- | --- |
| 上流のモデルが採用した広い族 `tensorAut` | 差は正 | [`gap_pos`](../Iut/WallEquiv/Ind2Orbit.lean#L1624-L1628) |
| 各因子の対数殻の開部分格子をすべて保つ族 | この族で計算した差はゼロ | [`gapOpenStable_eq_zero`](../Iut/WallEquiv/Ind2Fidelity.lean#L299-L301) |

計算に使う族が異なるので、二つの結論は両立します。[局所項の計算と出典](https://github.com/lana-agents/iut/issues/2)も参照してください。

**残る問題** は、原論文の `Ism` の作用を、このモデルの各因子でどう表すかです。[問題8(c)](../OPEN_PROBLEMS.md#p8)の手順3までに、有限拡大体上での `ℚ_p` 線形性を示しました。手順4の `IsmFactorStatement` と、そこから期待される `GapIsmStatement` は、[命題を定義した段階](../Iut/WallEquiv/IsmStatements.lean)です。[別の研究で固定座標を使った結果との比較](../prior-art/reviews.md#p8-fixed-ism)を整理しています。

**ABC 予想について**、上流から継承した[定理](../Comparator/Solution.lean) `Iut.abc_of_cor312Variant` は `Iut.Cor312VariantHolds → _root_.ABC` という条件付きの含意です。[`Iut.classicalABC_of_variant`](../Iut/MainTheorem.lean) は `Cor312VariantHolds → ClassicalABC` だけを確かめます。[系3.12の変種](../Iut/Cor312/Statement.lean)は仮定です。このリポジトリではその仮定、一般の `Wall`・`Wall.SSIneq`、ABC 予想は未証明です。IUT 全体の検証も完了していません。`Thm311Package`、`MultiContainer`、`EtaAlg`、`LogThetaLattice` についての結果は、それらの形式モデルに関するものであり、すべての本物の初期 Θ データについての主張ではありません。

<details>
<summary>setup のあとで宣言と公理を見る</summary>

```sh
lake env lean --stdin <<'LEAN'
import Iut.WallEquiv.Ind2Fidelity
#check Iut.WallEquiv.gap_pos
#check Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero
#print axioms Iut.WallEquiv.gap_pos
#print axioms Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero
LEAN
```

</details>

### 参加する

- **文献を照合する。** [開部分格子での安定性](../Iut/WallEquiv/Ind2Fidelity.lean#L118-L125)を [IUT II, Example 1.8(iv)](https://ems.press/journals/prims/articles/201526) および [Minamide–Tsujimura, Theorem 7.4](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1973.pdf#page=59) と比べられます。箇所と足りない仮定を添えて、[出典や説明の修正](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=3-correction.yml)を提案できます。
- **再現結果を共有する。** [再現報告](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=4-report.yml)に実行記録を添えます。失敗時のログに個人情報が含まれていないか確認してください。
- **補題や反例に取り組む。** [先行研究](../PRIOR_ART.md)と[過去の試行](../attempts/README.md)を確認し、[対象を一つ予約](../CONTRIBUTING.md#claim-a-target)します。予約は最後の進捗報告から72時間有効です。AI エージェントを使う場合も同じ検証を行います。[エージェント向けの手順](../AGENTS.md)

[Apache-2.0](../LICENSE) · [著作権と変更点](../NOTICE) · [引用情報](../CITATION.cff) · [原論文へのリンク](../references/README.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)
