# IUT Proof Explorer

[日本語はこちら](#日本語) · [日本語ガイド](docs/ja.md) · [Review the two gap theorems](.github/README.md) · [Open problems](OPEN_PROBLEMS.md) · [Release notes](RELEASE_NOTES.md) · [How to cite](CITATION.cff) · [Apache-2.0](LICENSE) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)

IUT Proof Explorer studies how the choice of local automorphisms changes a log-volume gap in a Lean 4 model of inter-universal Teichmüller theory (IUT). This independent fork adds [eleven modules](RESEARCH.md#source-headers-of-the-added-modules) to the [LANA baseline](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a). The initial Θ-data, IUT IV §1 and the conditional ABC implication come from upstream. [Attribution](NOTICE)

**Beta source snapshot · 2026-12-12.** The Lean sources and dependency pins match `v0.1.0-beta`. Lean and Mathlib are pinned to `v4.32.0`. Read the [kernel and cache limitations](RELEASE_NOTES.md#known-limitations) before interpreting a successful run.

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

## Review a result

For every `D : InitialThetaData` in the formalization, the enlarged `tensorAut` family gives [a positive gap](Iut/WallEquiv/Ind2Orbit.lean#L1624-L1628). Restricting to automorphisms that preserve each open sublattice of the log-shell gives [zero for that family](Iut/WallEquiv/Ind2Fidelity.lean#L299-L301). The paper-to-model comparison remains open here. See [Problem 8(c)](OPEN_PROBLEMS.md#p8) and [related work on fixed coordinates](prior-art/reviews.md#p8-fixed-ism).

**The ABC statement is conditional.** [`Iut.abc_of_cor312Variant`](Comparator/Solution.lean) proves `Iut.Cor312VariantHolds → _root_.ABC`. Its hypothesis, the general `Wall` and `Wall.SSIneq` statements and unconditional ABC remain open here. Results on `Thm311Package`, `MultiContainer`, `EtaAlg` and `LogThetaLattice` concern those formal models. This project does not verify IUT. [Literature and scope](formalization.yaml)

## Run a small example or contribute a lemma

Use a Git checkout. The following example needs Git and [elan](https://github.com/leanprover/elan). If you already have a checkout, start at the `export` line. A source archive also works for this small example after unpacking.

```sh
git clone https://github.com/hirorylabo/iut-proof-explorer.git
cd iut-proof-explorer
export XDG_CACHE_HOME="$PWD/.cache-home"
lake exe cache get
lake env lean Iut4Sec1/Combinatorics/RangeAverages.lean
```

If you received the standalone Git bundle, replace the first command with `git clone iut-proof-explorer-2026-12-12.bundle iut-proof-explorer`. This creates a working checkout with the source history for the snapshot. The optional prebuilt outputs are distributed separately.

Exit code 0 checks the two arithmetic identities in the example. To reproduce the research results, follow [Setup](#setup) and [inspect both declarations](.github/README.md#reproduce-the-two-results). Record `git rev-parse HEAD` for reproducibility.

**Checking from source.** In a separate clean clone without restored project outputs, run `IUT_AUDIT_JOBS=2 ./scripts/cloud_ci.sh --full HEAD`. This still uses the Mathlib cache. It builds the LANA libraries and this project, then runs the audits. Allow several hours and substantially more disk space than for setup. [Measurements](Plans/LocalBuildAcceleration.md)

**Contributing.** Check [prior work](PRIOR_ART.md), [attempts](attempts/README.md) and open claims. [Claim one target](CONTRIBUTING.md#claim-a-target) for 72 hours before writing a proof. Counterexamples and source corrections are welcome. Human and agent-assisted submissions follow the [same review criteria](CONTRIBUTING.md).

<a id="quick-start-contribute-a-lemma-in-one-agent-session"></a>

<details>
<summary>Optional starter prompt for a coding agent</summary>

```text
You are contributing to IUT Proof Explorer, a Lean 4 (v4.32.0 + Mathlib) research
repository. Your goal for this session is ONE verified lemma or ONE verified counterexample.

1. Read AGENTS.md first and follow it strictly. Then read OPEN_PROBLEMS.md, and skim
   RESEARCH.md and attempts/P<n>/ so you do not repeat known dead ends. Run
   ./scripts/prior_art_check.sh --topic P<n> --review and read PRIOR_ART.md for your problem so
   you do not redo work that already exists in another repository.
2. Pick one problem from OPEN_PROBLEMS.md, or one sub-lemma of it, that fits in this
   session and that no open issue labelled `claim` holds. Before writing any proof, state
   the exact Lean theorem you will prove, with every hypothesis explicit in the signature,
   and open (or ask your operator to open) a claim issue with that statement.
3. Hard rules: never use sorry, admit, axiom, constant, native_decide, ofReduceBool, implemented_by or unsafe,
   not even in comments. Never modify InitialThetaData, Wall, Wall.SSIneq,
   Corollary312Variant, Cor312VariantHolds, Comparator/, LICENSE, or scripts/.
4. Put new code in a new file (Apache-2.0 header, imported from Iut.lean). Once per
   clone, run IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup. Verify with:
     lake env lean <your file>
     #print axioms <your theorem>   -- must be only [propext, Classical.choice, Quot.sound]
     ./scripts/local_check.sh       -- build, trust and axiom checks of the changed files
   Remove the temporary #print axioms line before committing.
5. If the target statement turns out to be false, prove the counterexample in Lean
   instead. That counts as a result.
6. If you run out of budget, stop cleanly. Copy attempts/TEMPLATE.md to
   attempts/P<n>/<date>-<slug>.md with the exact goal state, what you tried, and why it
   failed, so the next agent can continue. Comment on the claim issue with a link to it.
7. Finish with a short report: theorem names, hypotheses, #print axioms output, whether
   the result covers every genuine InitialThetaData or only a formal model, and what
   remains open. Never claim this proves IUT, Wall, SSIneq, or ABC.
```

</details>

<a id="start-on-a-mac"></a>

## Setup

Install Git, elan, curl, tar, zstd and Python 3. On Apple silicon use a native arm64 shell. Install the Xcode Command Line Tools and [Homebrew](https://brew.sh) if needed, then run `brew install elan-init zstd` and `elan-init -y --default-toolchain none` once. Linux users can install the same tools through their distribution and [elan](https://github.com/leanprover/elan). Windows has not been tested.

Allow about 2 GB of downloads, 12 GiB of free space with the pinned Lean toolchain, or 16 GiB without it. From the repository root run

```sh
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

Setup fetches the Mathlib cache and the `lake-cache` release, verifies the archives against their SHA-256 manifest, runs `lake build --no-build` and prints the axioms of both theorems. An up-to-date checkout skips the download. The command above fails if targets are stale. To allow a potentially hours-long build of missing targets, use `./scripts/local_check.sh setup` without the environment variable.

A fresh Ubuntu 24.04 x86_64 clone with the toolchain installed took 2 min 34 s after the December 9 cache refresh. All 12,395 jobs were current. On December 12, setup in a fresh local M1 clone took 3 min 49 s with the same archives and zero rebuilds. Both runs used authenticated downloads. [Run records](RESEARCH.md#refreshed-release-outputs-and-a-fresh-linux-clone-2026-12-09)

The installer needs access to the GitHub release. A private staging copy requires an authorized GitHub CLI login. An account is unnecessary when both the repository and release are public. A restored `.olean` file is reused without a kernel recheck.

For a [reproduction report](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=4-report.yml), review `.lake/setup/record.md` and include it with your result. If setup stopped earlier, redact personal paths and credentials from any logs you share.

**Coding agents.** Read [AGENTS.md](AGENTS.md) first. Claude Code skills are in [`.claude/skills/`](.claude/skills/). The optional [`.mcp.json`](.mcp.json) runs `lean-lsp-mcp==0.33.0` via `uvx`. Review it before enabling the project server.

## What IUT Proof Explorer Adds

IUT Proof Explorer investigates unexplored proof paths, structural obstructions, and exact local-global estimates around `Iut.Wall`, `Iut.WallEquiv`, and `Iut.Concrete` without duplicating upstream's MR0–MR30 multiradial reconstruction roadmap ([`Iut/Multiradial/ROADMAP.md`](Iut/Multiradial/ROADMAP.md)).

### Key New Lean-Verified Results (`Iut/WallEquiv/`)

All new theorems depend **only** on `[propext, Classical.choice, Quot.sound]`, add zero `sorry`/`admit`/non-standard axioms, and introduce zero unreviewed `Prop`-field structures:

1. **Exact `(Ind2)` Orbit Hull, Closed Form, Positivity & Bounds (`Iut/WallEquiv/Ind2Orbit.lean`)**:
   - `LocalConstruct.leastHull_orbitUnion_incl`: for every prime `p`, a tuple of places over `p`, and nonzero `y` in the indicated factor, `hull(⋃_{φ ∈ tensorAut} φ(incl_l(y) · ⊗𝓘)) = p^{κ(y)} · hull(⊗𝓘)`, where `κ(y) = logShellExp w y` is the maximal `ℤ_p`-lattice scaling exponent.
   - `WallEquiv.ind2Term_eq`: exact closed form `ind2Term D i p c = (ord_p(q_v^{j²}) − κ) · log p` (formalizing in Lean on `lana-agents/iut` definitions the closed-form formula derived on paper in `turahigashi/iut-explicit-initial-theta`, `ind2-gap`, Zenodo 24039377).
   - `WallEquiv.ind2Term_eq_zero_iff` / `ind2Term_eq_zero_iff_smul_logShell_eq` / `ind2Term_eq_zero_of_unramified`: exact iff vanishing criteria and unconditional vanishing at odd unramified places (including good places over mixed-profile bad primes); plus `ind2Term_two_unramified` (`∈ {0, log 2, 2 log 2}` at `p = 2`).
   - `WallEquiv.ell_dvd_ramIdx_of_bad`, `WallEquiv.ind2Term_pos_of_isBadK`, `WallEquiv.ind2Term_ge_of_isBadK`, `WallEquiv.gap_pos`: for **every genuine `InitialThetaData` `D`**, `D.ℓ ∣ ramIdx D.Kt v` at every bad place, `ind2Term ≥ log p / (2ℓ[F:ℚ]) > 0`, and **`0 < gap D` unconditionally** (under the project's enlarged `tensorAut`).
   - `WallEquiv.gap_le_sum_log_add` & `WallEquiv.gap_le_sum_log_of_tame`: explicit upper bounds on `gap D` independent of `ord_w(q_w)`.
2. **Indeterminacy Group Hierarchy & Generalized `ScalarScale` (`Iut/WallEquiv/Ind2Tiers.lean`, `Iut/WallEquiv/Unexplored.lean`)**:
   - Falsified the naive chain `unitScalarAut ⊆ fieldAut` (`not_unitScalarAut_subset_fieldAut`: `−1 ∈ unitScalarAut ∖ fieldAut` and `unitScalarAut ∩ fieldAut = {id}`); proved the exact diamond `tier_chain`: `unitScalarAut ∪ fieldAut ⊆ fieldUnitAut ⊆ tensorAut ⊆ latticeAut`.
   - `norm_algEquiv_completion_eq` & `gapField_eq_zero` / `gapUnitScalar_eq_zero` / `gapFieldUnit_eq_zero`: `ind2TermWith` and `gapWith` vanish **identically** at every finite prime for `unitScalarAut`, `fieldAut`, and `fieldUnitAut`. The strict separation (`exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero`) compares those families inside the formalization. Relating the combined (Ind1) and (Ind2) actions in the papers to the enlarged family is an open problem.
   - Generalized `ScalarScale` (`ind2Term_eq_zero_of_scaleElt_eq_mul`, `leastHull_thetaWith_eq_of_sandwich`, `scalarScale_of_qroot`) and proved `gap_eq_zero_iff_ind2Term` + `ind2Term_le_ind2TermLit` (ruling out the literal `(Ind1)`-union as a gap-closing shortcut).
3. **Global Container Lower Bound, Bounded Non-Derivability & Non-`ThetaShift` Walls (`Iut/WallEquiv/ContainerAndWall.lean`)**:
   - `ContainerAndWall.logVol_hull_vcI_ge` & `logVol_hull_vcI_nonneg` & `logVol_hull_vcI_pos`: proved `((ℓ* + 3)/2) · log π ≤ logVol D (hullOf D (vcI D))` (hence `0 < logVol D (hullOf D (vcI D))`) for **every genuine `InitialThetaData` `D`**, discharging the previously unformalized lower bound noted in `NonDerivable.lean`.
   - `NonDerivable.bounded_nonDerivability`, `xi_forced_iff_linear`, `var_forced_iff_linear`: even with `0 ≤ V` and an IUT IV upper estimate `R ≤ C − s'·a` (`0 < s' < s`) enforced (`IsBoundedPackage`), `Xi` (`⇔ SS`) and `Var` remain non-derivable; a linear coupling `κ·a ≤ V` forces them iff `κ ≥ s − 1`.
   - `Wall.shiftAlg`, `exists_lgpLaw_wall_iff_variant`, `exists_wall_not_thetaShift`: `ThetaShift` is the exact dividing line in the `EtaAlg` model between `SSIneq` and `Corollary312Variant` among `LGPLaw` + `SHESides` + `Multiradial` + `IPL` algorithms.
   - `NonDerivable.exists_package_rowWall_not_var` (`Unexplored.lean`): one-sided Kummer drift `k = s − 1` (`0 ≤ V`) does not yield `Var`.
4. **Consequences of `gap_pos` Across the Modules (`Iut/WallEquiv/Synthesis.lean`)**:
   - `Synthesis.not_forall_ind2Term_eq_zero_of_bad`, `not_forall_scalarScale_of_bad`, `not_scalarScale_of_isBadK`: the hypotheses of `ss_iff_variant_of_ind2Term` and `ss_iff_variant_of_scalarScale` never hold for genuine `D`.
   - `Synthesis.ss_imp_variant_lt`: `SSIneq D → −|log q| < −|log Θ|` (strict); `gapField_lt_gap`, `gapFieldUnit_lt_gap`, `exists_tensorAut_not_fieldUnitAut`: the tier separation is strict.
   - `Synthesis.shiftMax_eq_gap_sub`, `not_thetaShift_shiftAlg_shiftMax`, `exists_lgpLaw_wall_not_thetaShift_iff_variant`, `not_apt_shiftAlg`: the algorithm realizing the variant is never `ThetaShift`, and every `shiftAlg` violates (C9) APT.
   - `Synthesis.gap_lt_rhs_add`, `summary`: `0 < Δ(D) < −|log Θ| + s·|log q|`, combining `gap_pos`, `gapField_eq_zero`, and `logVol_hull_vcI_pos`.
5. **Stability under open sublattices (`Iut/WallEquiv/Ind2Fidelity.lean`).** For the factor automorphisms satisfying `OpenStable`, the induced gap is zero (`Ind2Fidelity.gapOpenStable_eq_zero`); such an automorphism is a `ℤ_p`-scalar (`exists_eq_smul_of_openStable`), and the tier's gap is strictly below `gap D` (`gapOpenStable_lt_gap`). The formal bridge from the paper's `Ism` action to `OpenStable` remains open. Separately, Urahigashi's Theorem 7.1 (Zenodo 10.5281/zenodo.24572663, not checked here) proposes that the combined (Ind1) and (Ind2) maps reach the `tensorAut` hull at small places. Neither comparison is formalized, so these results do not decide whether the positive gap of `gap_pos` reflects IUT III or the enlarged family. [Lean proof](Iut/WallEquiv/Ind2Fidelity.lean) · [Problem 8](OPEN_PROBLEMS.md#problem-8-an-ind1-faithful-tier-and-the-formal-bridge-from-ism)
6. **`Ism` and the open sublattices of the log-shell (`Iut/WallEquiv/IsmNorm.lean`, `IsmLog.lean`, `IsmLinear.lean`).** These modules cover part of Problem 8(c). For `K` finite over `ℚ_p` and `ι ∈ Multiradial.PrimeStrip.Ism p K`, `ι` maps every finite-index subgroup of `latticeH p K ⊤` onto itself (`IsmNorm.map_eq_of_relIndex_ne_zero`, from norm maps and the existence theorem in the pinned `lana-agents/local-class-field-theory`). Such an `ι` lies in upstream's `Reconstruction.Ism` (`IsmLog.toRec_mem_Ism`), and upstream's `ismLogEquiv` maps every additive subgroup between `p^n·𝓘_K` and `𝓘_K` into itself (`IsmLog.ismLogEquiv_mem_of_le`). It is also `ℚ_p`-linear on `K` (`IsmLinear.ismLogEquiv_smul`); the continuity this needs is derived from that stability, not assumed. Minamide–Tsujimura prove the stronger `Ism(G_K) = ℤ_p^×` on paper; new here is only the Lean proof on upstream's definitions. The comparison with `Factor` (step 4) and the resulting zero gap for the image of (Ind2) are stated in `Iut/WallEquiv/IsmStatements.lean` but not proved, so `gapOpenStable_eq_zero` does not yet apply formally to (Ind2). [Lean proofs](Iut/WallEquiv/IsmLinear.lean) · [Statements](Iut/WallEquiv/IsmStatements.lean) · [Research log, Phases 6 to 8](RESEARCH.md#4-research-phases--lean-verified-results)

### Project Documentation for Contributors & AI Agents

- [`AGENTS.md`](AGENTS.md) — rules, honesty boundaries, and verification gates for AI agents
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — contribution standards for mathematicians and Lean developers
- [`ROADMAP.md`](ROADMAP.md) — research tracks separated from upstream MR0–MR30
- [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md) — self-contained open problems with theorem targets and verification steps
- [`RESEARCH.md`](RESEARCH.md) — chronological research log, deduplication survey, failed routes, and audit history
- [`attempts/`](attempts/README.md) — one file per attempt since 2026-12-06, including partial and failed ones
- [External work by open problem](PRIOR_ART.md) — browse reusable results, compare upstream changes and discover new repositories. [Recent decisions](prior-art/reviews.md)

---

# iut (Upstream Trunk Documentation)

> Historical documentation for the [pinned upstream baseline](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a). For current fork results, setup and review, use the sections above.

Inter-universal Teichmüller theory: the ABC/IUT trunk.

This repository holds the IUT-specific material — the parts of the programme that are
particular to Mochizuki's papers rather than independently established mathematics.
It does **not** verify IUT.

It carries these strands:

* **IUT4 §1 — "Log-volume Estimates."** A Lean 4 formalization of the self-contained
  mathematics in Section 1 of *Inter-universal Teichmüller Theory IV*. Merged here from
  `LANA-Project/iut4-sec1` with its history.
* **The Corollary 3.12 variant.** A project-owner-specified variant of IUT III,
  Corollary 3.12: initial Θ-data (IUT I, Definition 3.1), processions and tensor-packets
  of log-shells, the large volume container, its log-volume, and the holomorphic hull.
* **The implication to ABC.** The proof that the Corollary 3.12 variant implies the ABC
  conjecture, via IUT IV §1 (Theorem 1.10, the `Iut4Sec1` strand) and §2 (Corollaries
  2.2 and 2.3, using [`LANA-Project/genl`](https://github.com/LANA-Project/genl)).
  Tracked as taxis [#1449](https://taxis.lana.merten.dev/issues/1449). **The main theorem**
  is `Iut.classicalABC_of_variant` in [`Iut/MainTheorem.lean`](Iut/MainTheorem.lean):

  ```lean
  def Iut.Cor312VariantHolds : Prop :=
    ∀ D : InitialThetaData.{0}, Corollary312Variant (concreteVariantData D)

  theorem Iut.classicalABC_of_variant (h312 : Cor312VariantHolds) : ClassicalABC
  ```

  with axioms `propext`, `Classical.choice`, `Quot.sound` only.
* **The anabelian objects.** The model orbicurves of the Θ-data (`Iut/Anabelian/`):
  orbicurves as elliptic curves with level data, cusps as torsion quotients, the bad-place
  predicates from minimal Weierstrass models, their **genuine** étale fundamental groups,
  `k`-cores and tempered fundamental groups, and a proof that the anabelian part of initial
  Θ-data exists (IUT I, Definition 3.1(d)–(f); taxis
  [#276](https://taxis.lana.merten.dev/issues/276),
  [#279](https://taxis.lana.merten.dev/issues/279),
  [#1469](https://taxis.lana.merten.dev/issues/1469)). The Θ-data are stated directly about
  these objects; no interface remains.

Mochizuki's *Arithmetic Elliptic Curves in General Position* is **not** developed here;
it lives in [`LANA-Project/genl`](https://github.com/LANA-Project/genl).

## Status

* **Proved** (axioms `propext`, `Classical.choice`, `Quot.sound` only):
  `Iut.classicalABC_of_variant : Cor312VariantHolds → ClassicalABC`, whose only hypothesis is
  `h312`; the identification `Iut.LocalThetaData.pivBadEquivAndre : L.PivBad v ≃ₜ*
  X̲_v.andrePi1` of `Π_v` at the bad places with André's tempered group, with no hypothesis
  beyond the Θ-data; and Theorem B for the Tate curves of the Θ-data,
  `Iut.InitialThetaData.tate_nondegenerate` (for the geometric presentation, see below).
* **Not proved, and out of scope:** `Iut.Cor312VariantHolds` itself, i.e. the variant of
  IUT III, Corollary 3.12. The repository does not verify IUT.
* **Not formalized:** the bridge from Theorem B for the geometric presentation of the Tate
  orbicurve to `LocalThetaData.PivBad` (invariance under a change of Weierstrass model and the
  comparison with the Galois presentation `Genuine.orbifold`).

## Honesty boundary

Claims imported from IUT I–III, and mathematical infrastructure unavailable in Mathlib,
are kept behind explicit interfaces or certificates rather than introduced as axioms or
hidden inside helper structures. See the [implementation specification and honesty
boundary](Plans/Iut4Sec1Spec.md#2-honesty-boundary).

No certificate interface of another repository is used. The `p`-adic logarithm, the
log-shells and the normalized Haar log-volume of the tensor packets are constructed here
([`Iut/Concrete/LocalConstruct/`](Iut/Concrete/LocalConstruct), e.g.
`Iut.LocalTheory.componentVol`); the tower arithmetic of Theorem 1.10 is proved for the tripod
(`Iut.Tripod.towerArithmetic_of_towerLocalHyp`); and the prime-counting bound of
Proposition 1.6 is used with the factor `3/2`, proved from Mathlib's Chebyshev bound
(`Iut.primeCountingBoundExplicit`, `Iut.primeCountingHyp_holds`). Of the local-field seams,
[`padic-log-volume`](https://github.com/lana-agents/padic-log-volume) is a dependency (the
`p`-adic logarithm and the trace-duality lemmas); the repositories
[`elliptic-reduction`](https://github.com/lana-agents/elliptic-reduction) and
[`prime-counting`](https://github.com/lana-agents/prime-counting) are not dependencies (some
module docstrings still mention them as the original seams). The printed factor `4/3` of
Proposition 1.6 is not used and is not formalized.

**Statement corrections.** Two statements of the local theory of the tensor packets
(`Iut.LocalTheory`) were restricted when the construction showed the unrestricted statements
to be false for every construction: `componentVol_prime_preimage` (the scaling law `μ^log(p⁻¹U) = μ^log(U)
+ log p`) is stated for admissible regions of packets all of whose places lie over `p`
(it fails for `U = ∅`; see the remark in `Iut/Concrete/LocalConstruct/Volume.lean`), and
`prop14_iii` (IUT IV, Proposition 1.4(iii)) carries the same hypothesis that every place
of the packet lies over `p`: for a packet with a place not over `p` — the zero ring in
the construction — the log-volume is identically `0` while the bound is negative for
`ord_p(x)` large (`componentVol_eq_zero_of_not_isOver`). Both statements are only ever
applied to tuples of the fiber over `p` (`LocalTheory.tuple_isOver`), so the restriction
does not weaken the conditional results.

The Corollary 3.12 strand is a **specification / formal-statement project only**. Proving
the resulting proposition is explicitly out of scope. The formalisation must not silently
identify the variant with Mochizuki's published Corollary 3.12, and must not encode any
disputed implication as a proved theorem. Every assumption and specification boundary
should be visible in the types. The intended statement will differ in some respects from
the formulation printed in the IUT papers; the precise data, hypotheses, definitions and
conclusion are supplied per-issue by the project owner.

**Anabelian components of the Θ-data.** The conditions of IUT I, Definition 3.1(d)–(f)
that involve fundamental groups and cores are stated **directly about the genuine objects**,
with no parameter: the conditions — that `C̲_K` has `K`-core `C_K` (the one anabelian
condition that constrains the data), the cartesian covering diagrams, the local conditions at
the bad places, the cusps and `ε`, the valuation section — are fields of the Θ-data record
`Iut.InitialThetaData` (and of `Iut.OrbicurveData`, `Iut.LocalThetaData`); the étale and
tempered fundamental groups, the open immersions induced by the covers and the comparison
maps are *derived definitions* from these fields (not fields themselves, and not read by the
Corollary 3.12 variant):

* the orbicurves are the model orbicurves `Iut.Anabelian.Orbicurve` (`(E, ℓ, M, ±)`, standing
  for `(E/M) ∖ (E[ℓ]/M)` and its `±1`-quotient) with their covers, cusps, base change, Tate
  structures and the orbicurve types of *The Étale Theta Function*, Definitions 2.1, 2.5;
* the étale fundamental group is the genuine arithmetic étale fundamental group
  `Orbicurve.genuinePi1` (from `lana-agents/pi1`), a cover inducing the open immersion
  `Iut.Anabelian.genuinePi1Cover`;
* `k`-cores are the genuine cores `Iut.Anabelian.genuineHasCore` of [CanLift], §2;
* the tempered fundamental group is `Orbicurve.temperedPi1` with the continuous comparison
  `Orbicurve.tempToEtale : X.temperedPi1 →* X.genuinePi1`. **Honesty note:** this is the
  integral-model construction of
  [`tempered-fundamental-groups`](https://github.com/lana-agents/tempered-fundamental-groups)
  (for the presentation `[Spec R / A]` of the model orbicurve, over the canonical valuation of
  the base field). It is **identified with André's tempered fundamental group** at the
  places of the Θ-data: `Iut.LocalThetaData.pivBadEquivAndre : L.PivBad v ≃ₜ* X̲_v.andrePi1`
  ([`AndreLocal.lean`](Iut/Cor312/ThetaData/AndreLocal.lean)), with no hypotheses beyond the
  Θ-data, from Theorem A of that repository (`TemperedFundamentalGroups.andreEquiv'`,
  unconditional). Its hypotheses are proved here: the canonical valuation of `K_v` is `O_v`
  (F. K. Schmidt), a complete discrete valuation ring with finite residue field
  ([`AdicCompletion.lean`](Iut/Anabelian/AdicCompletion.lean)), and the characteristic-`0`
  presentation ring is smooth of Krull dimension `1` (`lana-agents/pi1`).

**Theorem B at the Tate curves of the Θ-data.** Theorem B of
`tempered-fundamental-groups` (`TemperedFundamentalGroups.TateOrbicurve.nondegenerate_of_normalForm`:
for a Tate curve in normal form over a complete DVR of mixed characteristic with perfect residue
field, the tempered group of `[(E ∖ (E[ℓ] + M)) / A]` has an open normal subgroup with infinite
quotient) is applied to the Tate curves of the Θ-data
([`TateTheoremB.lean`](Iut/Cor312/ThetaData/TateTheoremB.lean)):
`Iut.TateParameter.exists_normalForm` puts every Tate curve `E_q` of `tate-curves-theta` in normal
form (`m = v(q) ≥ 1`, `a₄(q) = ϖ^m u₄`, `a₆(q) = ϖ^m ε` with `ε` a unit), and

```lean
theorem Iut.InitialThetaData.tate_nondegenerate (D : InitialThetaData.{u}) (w : FinitePlace D.Kt)
    (hw : IsBadPlace D.E D.prime.torsionField D.VBad w)
    (M : AddSubgroup (D.tate.S w hw).t.tateCurve.toAffine.Point)
    (hM : (M : Set (D.tate.S w hw).t.tateCurve.toAffine.Point).Finite) (pm : Bool) :
    ∃ N : Subgroup (tateOrbicurve w (D.tate.S w hw).t D.ℓ M pm).affineOrbifold.canonicalTemperedPi1,
      IsOpen (N : Set _) ∧ N.Normal ∧
        Infinite ((tateOrbicurve w (D.tate.S w hw).t D.ℓ M pm).affineOrbifold.canonicalTemperedPi1 ⧸ N)
```

with `tateOrbicurve w t ℓ M pm = (E_q, ℓ, M, ±)` over `K_w`; axioms `propext`,
`Classical.choice`, `Quot.sound` only
(the general form over any completion `F_w` of a number field is `Iut.tateOrbicurve_nondegenerate`).
**Boundary:** this is about the tempered group of the *geometric* presentation
`Orbicurve.affineOrbifold` of the model orbicurve `(E_{q_w}, ℓ, M, ±)`, not literally about
`LocalThetaData.PivBad`, which is the tempered group of the local model `X̲_v` (curve
`E ×_F K_w`, isomorphic to `E_{q_w}` only after the change of variables `(D.tate.S w hw).C`) in its
Galois presentation `Genuine.orbifold`. Invariance of the tempered group under a change of
Weierstrass model and the comparison of the two presentations are not formalized.

[CanLift], Proposition 2.7 is the theorem `Iut.Anabelian.canLift27`
([`CanLift.lean`](Iut/Anabelian/CanLift.lean)); its consequence for the genuine cores,
`Iut.Anabelian.hasCore_oncePunctured`, is consumed where Θ-data are constructed. The core
condition on the curve of a point enters as the finiteness of the exceptional set of points
whose once-punctured curve fails to have the core `X/{±1}` after some extension of the base field
(`Iut.OrbicurveDataSection.HasCoreUniversally`, `Iut.Tripod.CoreFinitenessHyp`), which is
**proved** (`Iut.Tripod.coreFiniteness`, [`Core.lean`](Iut/Tripod/Core.lean)):
`j(E_λ) = 256(λ² − λ + 1)³/(λ²(λ − 1)²)`, so the exceptional points are roots of finitely many
nonzero polynomials.

**The variant is never strengthened.** `Iut.Cor312VariantHolds` ranges over all
`D : InitialThetaData` — exactly the Θ-data of IUT I, Definition 3.1, every condition stated
about the genuine objects — and over nothing else: the right-hand side, the `q`-pilot data
and the local theta data are the constructed ones (`Iut.concreteVariantData D`, a function of
`D`). Earlier versions quantified `h312` additionally over the fundamental-group theories
(interfaces `AnabelianGeometry`/`TemperedGeometry`, `EtalePi1Theory`/`TemperedPi1Theory`),
over arbitrary local-field theories `LocalTheory K`, local theta data `ThetaLocalData D LT`
and `q`-pilot inputs `QPilotInputs D`; all of these are now fixed to the constructions
(a narrowing of the hypothesis). (Interface change, 2026-10, before this refactor: the étale
theory formerly also required cores to be compatible with base change, [CanLift],
Proposition 2.3; it was removed because the existence of Θ-data never needed it — the
`K`-core over the `ℓ`-torsion field is obtained from [CanLift], Proposition 2.7 over that
field via `HasCoreUniversally`.)

**Reduction predicates and the cyclic-subgroup bound.** `HasGoodReductionAt`,
`HasMultiplicativeReductionAt`, `HasSplitMultiplicativeReductionAt` and
`HasStableReductionAt` (`Iut/Cor312/ThetaData/GlobalField.lean`) are stated up to a global
change of variables: Mathlib's reduction classes refer to the given Weierstrass model (they
assert its minimality), whereas IUT I, Definition 3.1(a) is a property of the curve. With
the model-bound form, stable reduction everywhere is false for the Legendre models of the
tripod points. In the curve-bound form it is **proved** for the curves `E_λ/F_λ` of the
tripod points (`Iut.Tripod.stable_reduction`, [`Iut/Tripod/StableOdd.lean`](Iut/Tripod/StableOdd.lean),
[`StableTwo.lean`](Iut/Tripod/StableTwo.lean)): at the places of odd residue characteristic
from the Legendre model `y² = x(x−1)(x−λ)` (good if `λ`, `λ−1` are units, multiplicative
otherwise) and its twist `E_{1/λ}` by `√λ ∈ F_λ` when `λ` is not integral; at the places over
`2` by an elementary form of Raynaud's criterion for the rational `3`-torsion: on an integral
model a point of order `3` has integral coordinates and integral tangent slope (its
`x`-coordinate is a root of `ψ₃ = 3x⁴ + …`, with `3` a unit), the integral change of
variables moving it to the origin with horizontal tangent gives the normal form
`y² + Axy + By = x³` (`Δ = B³(A³−27B)`, `c₄ = A(A³−24B)`), which is good or multiplicative
unless `A`, `B` are both non-units, and then the second independent point of order `3`,
whose `x`-coordinate is a nonzero integral root of `3x³ + A²x² + 3ABx + 3B²`, forces
`B ∈ 𝔪³` by a dominant-term argument, so that the model can be rescaled by a uniformizer.
Likewise the cyclic-subgroup bound of [GenEll] Lemma 3.5 (`cyclic_bound` in
`Corollary22Inputs`, `CurveInputs`) is stated for primes `ℓ ≥ 7` under (P2), as it is
used; quantified over all primes it fails for the curves of the points, whose 3- and
5-torsion is rational. It is **proved** for the tripod curves in a form **weakened at the
prime `2`** (`Iut.Tripod.cyclicBoundOdd`, [`CyclicIsogeny.lean`](Iut/Tripod/CyclicIsogeny.lean)):
`(ℓ−2)/24 · (log q_∀ − log q₂) ≤ 2 log ℓ + T_K`, where `log q₂` is the part of `log q_∀`
supported over `2`. The interface `cyclic_bound` of `Corollary22Inputs`/`CurveInputs` was
changed to this form (and the threshold of Corollary 2.2 raised by the `2`-adic bound `B_K`);
the proof of (P4) closes unchanged, since `log q₂ ≤ B_K` on `K`. The proof avoids Faltings
heights: over the ℓ-torsion field, the Vélu ratios
`r_i = ∏_{Q ∈ H∖0} (x(T_i) − x(R_i+Q))/(x(T_i) − x(Q))` of the points `T₁ = (0,0)`, `T₂ = (1,0)`
of order `2` and halves `R_i` (`2R_i = T_i`, using `√λ, √(1−λ), √−1 ∈ F_λ`) are nonzero and
Galois-invariant, and satisfy `r_i (x(T_i) − x(R_i)) = ∑_Q x(T_i+Q) − ∑_Q x(R_i+Q)`
(Vélu's product formula, `Heights.Velu.prod_mul_sum_sub_sum` in
[`lana-agents/heights`](https://github.com/lana-agents/heights)). The product formula for
`ρ = r₁r₂ ∈ F_λ` combines: at the odd multiplicative places, where `H` is the graph line
([GenEll] Lemma 3.2(i), `Iut/Tripod/CyclicLocal.lean`), the Tate coordinates give
`|ρ|_v⁴ ≤ |q_v|^{ℓ−1}` (`Iut.CyclicTate.ratio_mul_bound`); at the other finite places the
`x`-coordinates of `4ℓ`-torsion points are almost integral (Newton bound on `ψ_{4ℓ}`,
`Iut.TorsionNewton.apply_x_le_legendre`), losing `log|ℓ|⁻¹` and a `K`-bounded amount over `2`;
at the archimedean places they are `O(ℓ²)` by the complex uniformization of `heights`
(`Heights.exists_torsion_x_bound`). The full form `Iut.Tripod.CyclicGraphBoundHyp` (with
`log q_∀`) is kept as an unused, unproved `Prop`: it additionally needs Lemma 3.2 at the
multiplicative places over `2`, where the Tate uniformisation of `tate-curves-theta`
(`‖2‖ = 1`) is not available.

## Current scope (IUT4 §1)

The library proves the real-arithmetic error bound used in Proposition 1.4(iii), the
finite weighted-average identity of Proposition 1.7, the elementary range identities
(E1)/(E2), positive finite packet-weight normalization, and the finite-support
arithmetic-divisor foundations of Definition 1.9(i), including normalized global-degree
invariance under pullback.

It also proves a related raw-degree local-ratio invariance theorem. It does **not** claim
Definition 1.9(ii)'s displayed globally normalized quotient: under the implemented
pullback, that numerator is invariant while its local-degree denominator scales by the
extension degree. The blueprint labels this boundary explicitly.

Later Section 1 results remain planned, partial, or conditional as recorded in the
specification. In particular, IUT I–III inputs and missing elliptic or reduction
infrastructure must appear as ordinary theorem arguments when used. (The exact
prime-counting coefficient `4/3` of Proposition 1.6 is unavailable in the pinned Mathlib
release; the `Iut` library uses the factor `3/2`, which Mathlib provides and which suffices,
see below.)

## Corollary 3.12 variant strand (`Iut`)

The `Iut` library states the project-owner-specified variant of IUT III,
Corollary 3.12 (taxis [#33](https://taxis.lana.merten.dev/issues/33)):
`Iut.Corollary312Variant` in [`Iut/Cor312/Statement.lean`](Iut/Cor312/Statement.lean),
a `Prop`-valued definition `−|log(q)| ≤ −|log(Θ)|` that is deliberately left without
proof and without axiom. The stack beneath it:

* **Initial Θ-data** (IUT I, Definition 3.1; taxis #38–#42):
  [`Iut/Cor312/ThetaData/`](Iut/Cor312/ThetaData). Reduction predicates, the field of
  moduli `ℚ(j)`, torsion rationality, the mod-`ℓ` representation pinned to the genuine
  Galois action on `E(F̄)[ℓ]`, and the `ℓ`-torsion field `K` are real Mathlib content;
  orbicurves, fundamental groups, cores and tempered groups are the genuine objects of
  `Iut/Anabelian/` (see the honesty boundary; taxis #7, #10, #11, #13, #276, #279). Bad-place Tate `q`-parameters come from
  [`tate-curves-theta`](https://github.com/lana-agents/tate-curves-theta) (taxis #37).
* **The large volume container, log-volume, and holomorphic hull** (taxis #43–#45):
  [`Iut/Cor312/Container.lean`](Iut/Cor312/Container.lean),
  [`LogVolume.lean`](Iut/Cor312/LogVolume.lean),
  [`HolomorphicHull.lean`](Iut/Cor312/HolomorphicHull.lean) and neighbours. Interface
  amendments made for the concrete instantiation: packet summands are commutative rings
  (the tensor products of local fields are products of fields), integral structures are
  sets (the archimedean one is the unit ball), the packet-volume combination law is
  stated for nonempty components, and a hull system carries the class of hull regions
  among which its hull is least (all `a·O` with every direct-summand component of `a`
  nonzero, IUT III Remark 3.9.5(i)).
* **LHS/RHS** (taxis #34/#35): `−|log(q)|` from the bad-place `q`-orders with the
  `(1/2ℓ)` normalization recorded in IUT IV, and the procession-normalized log-volume of
  the holomorphic hull of the theta-pilot region.

### Concrete instantiation of the inputs (`Iut/Concrete/`)

Every input of the variant is given a concrete implementation, as a function of the
initial Θ-data `D` alone (`Iut.concreteVariantData D`); there are no residual interfaces:

* [`LocalTheory.lean`](Iut/Concrete/LocalTheory.lean) — the local arithmetic of a number
  field: ramification indices, residue degrees, weights, `ord_p` and the different exponents,
  defined from Mathlib.
* [`LocalConstruct/`](Iut/Concrete/LocalConstruct) — the **construction** of the local
  theory of the tensor packets `⊗_j K_{v_j}` of a number field (taxis #4, #278), exposed in
  [`Theory.lean`](Iut/Concrete/LocalConstruct/Theory.lean) as the definitions
  `Iut.LocalTheory.Tensor`, `integral`, `logShell`, `componentVol`, `admissible`, `indAut`,
  `incl` and the theorems about them (least hull regions, IUT IV Propositions 1.2,
  1.4(iii),(iv), 1.5(iii),(iv)): the packets as
  `PiTensorProduct`s of the completions over `ℚ_p`/`ℝ` with their norm topology
  (`Packet.lean`), the order `R_I = ⊗ 𝓞_{v_j}` (`Integral.lean`) and the maximal order
  `(R_I)^∼` as the integral closure of `ℤ_p` — bounded because the packet is reduced
  (formally unramified over `ℚ_p`) and embeds in the product of its residue fields
  (`MaximalOrder.lean`), at `∞` the integral structure `B_I` of IUT IV Proposition 1.5(iii) —
  the product of the unit balls of the copies of `ℝ`, `ℂ` in the decomposition of the
  (reduced) packet into its residue fields (`Archimedean.lean`) —, the
  normalized Haar log-volume with its scaling laws (`Haar.lean`, `Volume.lean`), the
  admissible class (`Admissible.lean`), the Galois automorphisms `⊗ σ_j` of a packet
  (`Indeterminacy.lean`, `ThetaAdmissible.lean`),
  the `p`-adic logarithm (from
  [`padic-log-volume`](https://github.com/lana-agents/padic-log-volume)) and the log-shell
  `(2p)⁻¹·log(𝒪^×)` of a local field (IUT III, Definition 1.1; `LocalLogShell.lean`), the log-shell
  of a packet — the `(R_I)^∼`-module generated by their tensor product, containing
  `(R_I)^∼` (`LogShell.lean`) —, **the indeterminacy automorphisms** of IUT IV,
  Propositions 1.2 and 1.5 and IUT III, Theorem 3.11 (Ind2) (`IndAut.lean`): at a prime the
  tensor products `⊗_j g_j` of independent automorphisms `g_j` of the `ℤ_p`-lattices `𝓘_j`
  — *every* `ℤ_p`-linear automorphism of each factor's log-shell, a class that contains the
  image of `Ism` (IUT III, Proposition 1.2(vi), Theorem 3.11 (Ind2)) and is in general larger:
  a deliberate enlargement, which makes the region larger and the hypothesis weaker than with
  `Ism` exactly; it is smaller than the class of IUT IV, Proposition 1.2 (arbitrary
  automorphisms `φ` preserving `⊗_j 𝓘_j`, including non-tensor ones) —, at `∞` the
  maps `⊗_j ψ_j` with `ψ_j ∈ {id, conj, −1, −conj}` (independent actions of `{±1}` on the
  direct factors `ℝ`, `ℝ·i` of each factor; IUT III Theorem 3.11 (Ind1), (Ind2),
  Proposition 1.2(vii); `ArchIndAut.lean`), the archimedean log-shell — the closed unit
  ball of the tensor-product Hermitian metric for which each factor's log-shell (the disc of
  radius `π`) is the unit ball (IUT III, Proposition 3.2(ii)), contained in
  `(√2·π)^{|I|}·B_I` by Proposition 1.5 (`ArchLogShell.lean`) —, and
  the arithmetic of the number field — places over `p`, `∑ e_v f_v = [K : ℚ]`, the
  different (`Arithmetic.lean`), and the least hull regions at `∞` — least among all
  `a·B_I`, the polydisc with radii `sup_U |x mod 𝔪|` (`Admissible.lean`), and at the primes — least among all `a·(R_I)^∼`, computed
  componentwise in the residue fields of the packet with their spectral norms
  (`ResidueField.lean`, `Hull.lean`) — and IUT IV Proposition 1.4(iii) for the theta-pilot
  region `⋃_φ φ(x·⊗_j 𝓘_j)` (`ShellBound.lean`: `x·𝓘 ⊆ p^m·𝓘` by Proposition 1.2(i) — the
  log-lattice bounds with Mochizuki's `a_i`, `b_i`, `LogLattice.lean`,
  `FactorShell.lean`, `LatticeSandwich.lean` — and `d_i + a_i ≥ 1 + ord_p 2`, using
  `d_i ≥ (e_i − 1)/e_i`), (iv) at odd unramified primes (`Prop14Lattice.lean`, with
  `(R_I)^∼ = R_I` from the different bound of Proposition 1.1: `LocalDifferent.lean`,
  `PacketDifferent.lean`), and the integrality and log-volume of elementary scalings
  (`TensorIntegral.lean`, `ScaleVolume.lean`). No propositional input remains.
* [`Container.lean`](Iut/Concrete/Container.lean) — the container, log-volume data and hull
  system (least among all hull regions `a·(R_I)^∼` at a prime, among all `a·B_I` at `∞`), all
  proved from the constructions, for a section of places `V(k) → V(K)`
  (`LocalTheory.PlaceSection`): for the Θ-data the valuation section `V ≅ V_mod`
  (`InitialThetaData.placeSect`), so that, as in IUT III Propositions 3.1, 3.2, Theorem 3.11
  (Ind2) and Remark 3.1.1(ii), the direct summands of the packet at `v_ℚ` are indexed by the
  tuples of places of `V` over `v_ℚ`, with the weights `[(F_mod)_w : ℚ_{v_ℚ}]/[F_mod : ℚ]`
  summing to `1`. [`SectionAverage.lean`](Iut/Concrete/SectionAverage.lean) identifies the
  `V`-averages of the local estimates with `log(d^K_p)` (`K/F_mod` Galois, IUT I Remark 3.1.5,
  [`TorsionFieldGalois.lean`](Iut/Concrete/TorsionFieldGalois.lean); conjugate places have
  equal different exponents, [`GaloisPlaces.lean`](Iut/Concrete/GaloisPlaces.lean)) and with
  `log(q_p)/2ℓ` (`‖q‖ = ‖j(E)‖⁻¹`, `j(E) ∈ F_mod`).
* [`ThetaLocalConstruct/Data.lean`](Iut/Concrete/ThetaLocalConstruct/Data.lean) — the
  **local theta data** of `D` (IUT I, Example 3.2(iv)): the `2ℓ`-th roots
  `InitialThetaData.qroot` of the Tate parameters at the bad places of `K`, the comparison
  maps `F_w → K_v` and the bad residue characteristics, with their properties as theorems;
  the two facts used beyond the fields of `D` are theorems for every `D`
  (`InitialThetaData.bad_finite`, from the multiplicative reduction over `V_mod^bad`, and
  `InitialThetaData.twoTorsionRational`, `E[2] ⊆ E(F)` from the rational `6`-torsion).
* [`ThetaRegion.lean`](Iut/Concrete/ThetaRegion.lean) — the **concrete theta-pilot
  region**, modelling the indeterminacies of IUT III, Theorem 3.11: the union over the
  indeterminacy automorphisms ((Ind2)) of the images of `q_{v_l}^{j²}·⊗_l 𝓘_{v_l}` (the theta
  value acting on the tensor product of the log-shells, (Ind3)) for the label positions `l`
  allowed by (Ind1); the concrete `q`-pilot data (`InitialThetaData.qPilot`),
  `Iut.concreteVariantData D` and the hypothesis `Iut.Cor312VariantHolds` (IUT IV's reading of
  (Ind1): the label `j`), and `Iut.Cor312LiteralHolds` (the literal reading of IUT III,
  Corollary 3.12: all labels), with `Iut.cor312Literal_of_variant`
  ([`Literal.lean`](Iut/Concrete/Literal.lean)).
* [`Invariants.lean`](Iut/Concrete/Invariants.lean) — the Theorem 1.10 invariants of the
  tower `F_mod ⊆ F_tpd ⊆ F ⊆ K` defined from Mathlib: the tripodal field
  `F_tpd = ℚ(j, E[2])`, the normalized different degree `log N(𝔡_L)/[L : ℚ]`, the
  conductor degree, the distinguished primes and `log(d^K_p)`; the tower facts (R4),
  Steps (ii), (iii) form the `Prop`-structure `Iut.TowerArithmetic`, derived in
  `Iut/Tower/` from the residual local facts `Iut.TowerLocalFacts` (see below).
* [`Iut/Tower/`](Iut/Tower/) — **the tower arithmetic of Theorem 1.10**
  (`Iut.towerArithmetic_of_localFacts`, [`Main.lean`](Iut/Tower/Main.lean)): (R4),
  Steps (ii), (iii) for the tower `F_mod ⊆ F_tpd ⊆ F ⊆ K = F(E[ℓ])` from the global
  theory of Dedekind domains — the orders of ideals at places and `log N(I) = ∑_v ord_v(I)
  f_v log p_v` ([`Basic.lean`](Iut/Tower/Basic.lean)), `∑_p log(d^K_p) = log(d_K)`
  ([`LogDK.lean`](Iut/Tower/LogDK.lean)), `[K : F] ≤ |GL₂(𝔽_ℓ)|` by the Galois
  correspondence and (R4) ([`RamIdx.lean`](Iut/Tower/RamIdx.lean)), the tower formula
  `log(d_K) = log(d_{F_tpd}) + log N(𝔇_{K/F_tpd})/[K : ℚ]` and Step (ii)
  ([`Different.lean`](Iut/Tower/Different.lean)), the uniformity of ramification in Galois
  extensions, `e_u − 1 ≤ ord_u(𝔡)` and Step (iii) ([`StepIII.lean`](Iut/Tower/StepIII.lean))
  — together with the three **residual local facts** of `Iut.TowerLocalFacts`
  ([`Residual.lean`](Iut/Tower/Residual.lean); IUT IV, Proposition 1.8): for a place `v`
  of `K` over `u` of `F_tpd`, the wild ramification bound `v_p(e(v/u)) ≤ c_p` with
  `c_p = 12, 2, 1` at `p = 2, 3, 5`, `1` at `p = ℓ` and `0` otherwise (the tameness of `K/F`
  away from `ℓ` and of `F/F_tpd` away from `2·3·5`, with `e(v/w) ∣ [K : F] ∣ |GL₂(𝔽_ℓ)|`,
  `e(w/u) ∣ [F : F_tpd] ∣ 2¹²·3²·5`); Néron–Ogg–Shafarevich (`e(v/u) = 1` for
  `p ∉ {2,3,5,ℓ}`, `u` not bad); and `e(v/u) ≤ 30ℓ` for `p ∉ {2,3,5,ℓ}`. **The different
  bound of Proposition 1.3**, `ord_v(𝔇_{K/F_tpd}) + 1 ≤ e(v/u) + e_v·c_p`, is a theorem
  (`Iut.TowerLocalFacts.ordAt_different_le`,
  [`DifferentBound.lean`](Iut/Tower/DifferentBound.lean)): it is **Serre's bound**
  `ord_v(𝔇_{K/k}) ≤ e(v/u) − 1 + e_v·v_p(e(v/u))` (*Local Fields* III §6, Remark after
  Prop. 13; `Iut.ordAt_differentIdeal_add_one_le`), proved for arbitrary extensions of
  Dedekind domains with finite residue fields (`Iut.Serre.not_pow_dvd_differentIdeal`,
  [`SerreBound.lean`](Iut/Tower/SerreBound.lean)): by Mathlib's trace criterion it suffices
  to find `x ∈ J^{κ+1}` (`𝔭B = 𝔓^e J`, `κ = e_u v_p(e)`) with `Tr(x) ∉ 𝔭^{κ+1}`; after
  localizing at `𝔭` the trace modulo `𝔭^{κ+1}` is the trace of
  `B/𝔓^{e(κ+1)} × B/J^{κ+1}` over `A/𝔭^{κ+1}`, and `B/𝔓^{e(κ+1)}` is free of rank `e` over
  a Hensel lift `R' ≅ A/𝔭^{κ+1}[X]/(g)` of the residue extension (by Nakayama and a count),
  so its trace is `e·Tr_{R'/R}` with `Tr_{R'/R}` surjective
  ([`SerreCore.lean`](Iut/Tower/SerreCore.lean), [`QuotientBasis.lean`](Iut/Tower/QuotientBasis.lean)).
  For the curves of the tripod the wild ramification bound follows from the tameness
  of `K/F_λ` away from `ℓ` (`Iut.Tripod.TameTorsionHyp`), since
  `e(v/w) ∣ [K : F_λ] ∣ |GL₂(𝔽_ℓ)|` and `e(w/u) ∣ [F_λ : ℚ(λ)] ∣ 2¹²·3²·5` are theorems
  (`Iut.Tripod.padicValNat_relRamIdx_le_of_tame`,
  [`WildRamIdx.lean`](Iut/Tripod/WildRamIdx.lean)). **The tameness away from `2·ℓ`,
  Néron–Ogg–Shafarevich and the bound `e(v/u) ≤ 30ℓ` are theorems for the tripod**
  ([`TowerFacts.lean`](Iut/Tripod/TowerFacts.lean)): for a place of odd residue
  characteristic `p` the Legendre model `y² = x(x − 1)(x − λ)` (or that of `1 − λ`, `1/λ`) has
  good or multiplicative reduction, the kernel of reduction has no prime-to-`p` torsion (the
  `n`-division polynomial has degree `(n² − 1)/2` in `x` with leading coefficient `n`,
  [`ReductionKernel.lean`](Iut/Tower/ReductionKernel.lean)), and reduction is injective on the
  prime-to-`p` torsion of the points with nonsingular reduction; hence the inertia group
  (`e(v/u) = |I_v|`, Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`,
  [`Inertia.lean`](Iut/Tower/Inertia.lean)) fixes the prime-to-`p` torsion at a good place
  ([`TorsionRigid.lean`](Iut/Tower/TorsionRigid.lean), `Iut.relRamIdx_eq_one_of_torsion`;
  `Iut.Tripod.relRamIdx_eq_one_of_not_bad`, [`Unramified.lean`](Iut/Tripod/Unramified.lean),
  with the rigidity of the square roots `√−1, √λ, √(1 − λ)` of units) and acts unipotently on
  it at a multiplicative place (it moves a point of the node by a point with nonsingular
  reduction, [`MultiplicativeKernel.lean`](Iut/Tower/MultiplicativeKernel.lean);
  [`InertiaUnipotent.lean`](Iut/Tripod/InertiaUnipotent.lean)), so that `I_v(K/F_λ)` is an
  `ℓ`-subgroup of a group of order dividing `|GL₂(𝔽_ℓ)|`, of order `≤ ℓ`
  ([`BadRamIdx.lean`](Iut/Tripod/BadRamIdx.lean), `Iut.Tripod.not_dvd_relRamIdx_torsionField`,
  `Iut.Tripod.relRamIdx_torsionField_le`), and `I_w(F_λ/ℚ(λ))` has an index-`≤ 2` subgroup
  (fixing `√λ`, `√(1 − λ)`) acting unipotently on the `3`- and `5`-torsion, of order `≤ 15`
  ([`TpdInertia.lean`](Iut/Tripod/TpdInertia.lean), with the mod-`3` and mod-`5`
  representations of `Gal(F_λ/ℚ(λ))`, [`TpdTorsionRep.lean`](Iut/Tripod/TpdTorsionRep.lean)),
  giving `e(v/u) = e(w/u)·e(v/w) ≤ 30·ℓ` (`Iut.Tripod.relRamIdx_le_thirty_mul`). **The
  tameness of `K/F_λ` at the places over `2`** (`2 ∤ e(v/w)` for `v ∣ 2`,
  `Iut.Tripod.tameTwoHyp`, [`TameTwo.lean`](Iut/Tripod/TameTwo.lean)), where the reduction
  theory of the Legendre model is unavailable (`v(2) < 1`), is a theorem as well: `E_λ` has a
  good or multiplicative `w`-integral model there (the stable reduction from the rational
  `3`-torsion, [`StableTwo.lean`](Iut/Tripod/StableTwo.lean)); an element `σ` of order `2` of
  the inertia group `I_v` would act on `E(K)[ℓ]` as an involution, so some nonzero
  `Q ∈ E(K)[ℓ]` has `σ Q = −Q`, i.e. `σ x = x`, `σ y = −y − a₁x − a₃`; the tangent slope `λ`
  at `Q` satisfies `σ λ = −λ − a₁`, which forces `v(λ) > 1` (at a multiplicative model `a₁` is
  a unit and `v(σ λ − λ) = v(2λ + a₁) = 1` would contradict the inertia condition; at a good
  model `2y + a₁x + a₃ = y − σ y` is not a unit, so `3x² + 2a₂x + a₄ − a₁y` is, by the
  nonsingularity of the reduced curve over the residue field), whence `x(2Q)` is non-integral
  and `2Q` is a nonzero `ℓ`-torsion point of the kernel of reduction — impossible, since for an
  arbitrary integral model the kernel of reduction has no odd prime-to-`p` torsion
  (`Iut.IntegralTorsion.nsmul_ne_zero_of_one_lt`,
  [`IntegralTorsion.lean`](Iut/Tower/IntegralTorsion.lean): the division polynomials only
  depend on the `b`-invariants, which are unchanged by completing the square `y ↦ y − (a₁x +
  a₃)/2`); hence `σ` fixes `E(K)[ℓ]` and `σ = 1` by faithfulness
  ([`InertiaInvolution.lean`](Iut/Tower/InertiaInvolution.lean),
  `Iut.InertiaInvolution.map_eq_self`), so `|I_v| = e(v/w)` is odd. Hence `TowerLocalHyp` is a
  theorem (`Iut.Tripod.towerLocalHyp`). The fourth local input,
  `e(u/u₀) ≤ 2` for `F_tpd/F_mod` at `u₀ ∈ V_mod^bad` (`Iut.RelRamIdxModLeTwo`; the Tate
  uniformization of the `2`-torsion), is a **theorem for the curves of the tripod**
  (`Iut.Tripod.relRamIdx_tpd_le_two`, [`TpdRamIdx.lean`](Iut/Tripod/TpdRamIdx.lean)): at a
  place where `j` is non-integral one of `λ, 1/λ, 1 − λ` has positive valuation, only two
  of the six roots of the sextic are congruent to it modulo the place, and the inertia
  group of `ℚ(λ)/ℚ(j)`, of order `e(u/u₀)` (Mathlib's
  `Ideal.card_inertia_eq_ramificationIdxIn`), acts freely on the roots. The general theorem
  also takes `F_tpd/F_mod` Galois with `[F_tpd : F_mod] ≤ 6`,
  `[F : ℚ] ≤ 552960·[F_tpd : ℚ]`, the finiteness of the bad places and the description of
  the bad residue characteristics — all theorems for the curves of the tripod.
* [`Existence.lean`](Iut/Concrete/Existence.lean) — **initial Θ-data from an elliptic
  curve**: `Iut.EllipticCurveData.thetaData` builds IUT I, Definition 3.1 data for
  `(E/F, ℓ)` with `V_mod^bad` the places of `F_mod` not over `2ℓ` with multiplicative
  reduction, from `CurveArithmetic` (Prop 1.8 and places of `F/F_mod`), `TateInputs`,
  `ModEllRepData ℓ` and the anabelian construction (`Iut.AdmissiblePrimeData.orbicurveData`,
  `localThetaData`, [`Iut/Anabelian/Existence.lean`](Iut/Anabelian/Existence.lean)); the local height
  data of the curve; `Iut.CurveInputs` (the inputs of Corollary 2.2 in terms of the curves
  of the points), from which `ConcreteThetaDataExistence` is *proved*.

## Implication strand (`Iut/Implication`, `Iut/Concrete`)

The proof that the Corollary 3.12 variant implies ABC, along IUT IV
(taxis [#1449](https://taxis.lana.merten.dev/issues/1449)). Main theorems, all
sorry-free with standard axioms only:

* `Iut.Theorem110Invariants.theorem110`
  ([`Iut/Implication/Theorem110.lean`](Iut/Implication/Theorem110.lean)) — IUT IV,
  Theorem 1.10, `(1/6)·log(q) ≤ (1 + 20·d_mod/ℓ)·(log d_{F_tpd} + log f_{F_tpd}) +
  20·(e*_mod·ℓ + η_prm)`, from the variant, the local estimates of Steps (iv)–(vii), the
  arithmetic certificate of Steps (ii)–(iii), and the prime-counting bound of
  Proposition 1.6 (`Iut.PrimeCountingBound`, with the factor `3/2` in place of the printed
  `4/3`; the constant tracking absorbs the difference, and the printed conclusion is
  unchanged). The procession average (E1), (E2) and the constant tracking of Step (viii)
  are proved.
* `Iut.LocalHeightData.exists_prime_selection`
  ([`PrimeSelection.lean`](Iut/Implication/PrimeSelection.lean)) — Proposition 2.1(ii)
  and the choice of the prime `ℓ` with (P1)–(P3), from Chebyshev bounds.
* `Iut.Corollary22Inputs.c2` ([`Corollary22.lean`](Iut/Implication/Corollary22.lean)) —
  Corollary 2.2(ii),(iii): the inequality (C2) with `ε_E ≤ 1` outside a finite set,
  including the arguments for (P4), (P5) at large height.
* `Iut.statementII_of_cor312` ([`Corollary23.lean`](Iut/Implication/Corollary23.lean))
  — Corollary 2.3: statement (ii) of [GenEll] Theorem 2.1 from the variant for the data
  bundles satisfying a predicate, the inputs of Corollary 2.2 and the existence of suitable
  Θ-data.
* [`Iut/Concrete/Main.lean`](Iut/Concrete/Main.lean) — the predicate `IsConcrete` (the
  bundles `concreteVariantData D`) and the existence of suitable Θ-data in concrete form,
  with the local estimates of Theorem 1.10 *derived* for the concrete theta-pilot region
  ([`LocalEstimate.lean`](Iut/Concrete/LocalEstimate.lean): Propositions 1.4/1.5, the
  weighted average of Proposition 1.7, and (R4)).
* `Iut.Tripod.abc_of_variant` ([`Iut/Tripod/Main.lean`](Iut/Tripod/Main.lean)) — the
  implication for the tripod, with every input constructed or proved, and
  `Iut.classicalABC_of_variant` ([`Iut/MainTheorem.lean`](Iut/MainTheorem.lean)), the
  main theorem: `Cor312VariantHolds → ClassicalABC`.

The ABC target is `Iut.ABC T := T.StatementI` ([`Iut/Abc/Target.lean`](Iut/Abc/Target.lean)),
[GenEll] Theorem 2.1(i) for a height formalism `T` of
[`LANA-Project/genl`](https://github.com/LANA-Project/genl); the concrete height theory is
taxis #1452.

The former explicit inputs of the implication, each a structure whose fields were precise
target statements (see the taxis issues linked from #1449), and how they are discharged:

| Input | Content | Status |
| --- | --- | --- |
| local theory of the tensor packets (formerly the structure `LocalTheory K`) | tensor packets, log-shells, Haar log-volume, hulls, Props 1.4/1.5 | **constructed and proved**, now plain definitions and theorems (`Iut.LocalTheory.*`; [#1462](https://taxis.lana.merten.dev/issues/1462)) |
| local theta data (formerly `ThetaLocalData D LT`, `QPilotInputs D`) | `2ℓ`-th roots of the Tate parameters, `q`-degree base change, finiteness of the bad locus | **constructed** as definitions on `D` (`InitialThetaData.qroot`, `badChars`, `qPilot`), from the rationality of the ℓ- and 2-torsion and the multiplicative reduction over `V_mod^bad` |
| `Iut.TowerArithmetic D` | (R4), Steps (ii), (iii) of Theorem 1.10 for the tower `F_mod ⊆ F_tpd ⊆ F ⊆ K` | **proved for the tripod** (`Iut.Tripod.towerArithmetic_of_towerLocalHyp`) from the local facts `Iut.TowerLocalFacts` (three local fields: the wild ramification bound `v_p(e(v/u)) ≤ c_p`, Néron–Ogg–Shafarevich, the ramification bound away from `2·3·5·ℓ`), **theorems for the tripod** (`Iut.Tripod.towerLocalHyp`, [`TowerFacts.lean`](Iut/Tripod/TowerFacts.lean), including the tameness of `F_λ(E_λ[ℓ])/F_λ` at the places over `2`, `Iut.Tripod.tameTwoHyp`, [`TameTwo.lean`](Iut/Tripod/TameTwo.lean); the different bound of Prop 1.3 is the theorem `Iut.TowerLocalFacts.ordAt_different_le` (Serre's bound, [#1463](https://taxis.lana.merten.dev/issues/1463)) and the ramification bound `e(u/u₀) ≤ 2` of `ℚ(λ)/ℚ(j)` at the bad places is the theorem `Iut.Tripod.relRamIdx_tpd_le_two`), [#1493](https://taxis.lana.merten.dev/issues/1493) |
| `Iut.ChebyshevBound` | Proposition 2.1(ii) | **proved** (`Iut.chebyshevBoundExplicit`, threshold `10^12`, from Mathlib's Chebyshev bounds) |
| `Iut.PrimeCountingBound` | Proposition 1.6 (factor `3/2`) | **proved** (`Iut.primeCountingBoundExplicit`, from Mathlib's `θ(x) ≤ (log 4)·x` and the Abel-summation identity for `π`; `Iut.PrimeCountingHyp` is the theorem `Iut.primeCountingHyp_holds`), [#1466](https://taxis.lana.merten.dev/issues/1466) |
| `Iut.CurveInputs T K d` | the curves `E_x/F_x` of the points with [GenEll] §§1, 3 inputs | **constructed for the tripod** (`Iut.Tripod.curveInputs`); its remaining `Prop` `CurveFactsProp` (the cyclic-subgroup bound away from `2`) is **proved** (`Iut.Tripod.cyclicBoundOdd`), see below |
| `Genl.HeightTheory.ProofPackage` | [GenEll] Theorem 2.1 (ii) ⇒ (i) | not needed for the tripod target `StatementII` |
| `EllipticCurveData.CurveArithmetic` | Prop 1.8 | six of ten fields **proved** (`CurveArithmetic.ofCore`); for the tripod curves `√−1 ∈ F`, stable reduction (`Iut/Tripod/StableOdd.lean`, `StableTwo.lean`), `E[6]` rational and `F/F_mod` Galois of degree prime to `ℓ` (`Iut/Tripod/Galois.lean`) are all **proved** |
| `EllipticCurveData.TateInputs` | Tate parameters at the multiplicative places | **constructed** (`EllipticCurveData.tateInputs`) |
| `EllipticCurveData.ModEllRepData ℓ` | the mod-`ℓ` representation on `E[ℓ]` | **constructed** (`modEllRepData`) from `E[ℓ] ≅ (ℤ/ℓ)²` ([#277](https://taxis.lana.merten.dev/issues/277)) |
| anabelian existence (formerly `AnabelianExistence AG TG`) | IUT I, Definition 3.1(d)–(f): `C̲_K`, `ε`, `V` and the bad-place conditions | **constructed** for the genuine objects (`Iut.AdmissiblePrimeData.orbicurveData`, `localThetaData`) for curves whose once-punctured curve has the genuine core `X/{±1}` universally; see below |


### The tripod theorem with propositional inputs (`Iut/Tripod/`)

`Iut.Tripod.abc_of_variant` ([`Iut/Tripod/Main.lean`](Iut/Tripod/Main.lean)) states the
implication for the concrete tripod `ℙ¹ ∖ {0,1,∞}`: every object is constructed in this
repository and every hypothesis is a proposition about the constructed objects.

* [`Basic.lean`](Iut/Tripod/Basic.lean), [`Northcott.lean`](Iut/Tripod/Northcott.lean) —
  the height formalism `Iut.Tripod.tripodTheory`: points `λ ∈ ℚ̄ ∖ {0,1}`, `ptLE d` by the
  degree of the minimal polynomial, `htCan` the absolute logarithmic Weil height (Mathlib),
  `logDiff` the normalized log-discriminant of `ℚ(λ)`, `logCond` the normalized conductor
  of `λ` with respect to `{0,1,∞}`, and the valuation-bounded compactly bounded subsets
  `CompactlyBounded` (finite places over a finite set of primes containing `2`, and all
  archimedean places, bounded). Northcott over all number fields of degree `≤ d` is
  **proved** (`northcottHyp`, by bounding the coefficients of minimal polynomials). The
  target is `tripodTheory.StatementII`: ABC for points of bounded degree in a compactly
  bounded subset.
* [`Legendre.lean`](Iut/Tripod/Legendre.lean), [`CurveOf.lean`](Iut/Tripod/CurveOf.lean) —
  the Legendre curve
  `E_λ : y² = x(x−1)(x−λ)` over `F_λ = ℚ(λ, √−1, √λ, √(1−λ), E_λ[3], E_λ[5])` (the two
  extra square roots make `F_λ/ℚ(j)` Galois: the conjugates of `λ` give the twists of
  `E_λ` by `λ` and `1−λ`).
* [`Galois.lean`](Iut/Tripod/Galois.lean) —
  **proved**: `F_λ/ℚ(j)` is Galois of degree prime to every prime `ℓ ≥ 7`
  (`Iut.Tripod.galois_deg_prime_of_torsion_basis`, from `E_λ[n] ≅ (ℤ/n)²` for `n = 3, 5`).
  `Gal(ℚ̄/ℚ(j))` moves `λ` to one of its six conjugates `λ, 1−λ, 1/λ, 1/(1−λ), 1−1/λ,
  1−1/(1−λ)` (the roots of `256(T²−T+1)³ − j·T²(T−1)²`), and `F_λ` contains the square roots
  of all conjugates and the torsion fields of the conjugate curves, which are changes of
  variables `⟨√−1, 1, 0, 0⟩`, `⟨√λ, 0, 0, 0⟩` of `E_λ` (`Iut.Anabelian.vcEquiv`,
  `Iut.Anabelian.pointMap`); the degree is the product of the relative degrees
  `≤ 6, ≤ 2, ≤ 2, ≤ 2, ∣ 48, ∣ 480` of the tower `ℚ(j) ⊆ ℚ(λ) ⊆ … ⊆ F_λ`.
* [`CurveFacts.lean`](Iut/Tripod/CurveFacts.lean),
  [`TorsionDegree.lean`](Iut/Tripod/TorsionDegree.lean),
  [`Providers.lean`](Iut/Tripod/Providers.lean) — proved: `√−1 ∈ F_λ`, `E[6]` rational,
  `[ℚ(j) : ℚ] ≤ deg λ`, `[F_λ : ℚ] ≤ 552960·deg λ` (the torsion fields have degree
  `≤ |GL₂(𝔽_ℓ)|`, by the Galois correspondence), `log-diff = ` the different degree of the
  tripodal field `ℚ(λ)`; the curve-level data (Tate parameters, mod-`ℓ` representations,
  finiteness of torsion) — all **proved** (`Iut.Tripod.tripodProviders` is a closed term):
  the finiteness of the torsion of `E_λ(ℚ̄)` and the bases `E_λ(ℚ̄)[ℓ] ≅ (ℤ/ℓ)²` for primes
  `ℓ` ([`TorsionBasis.lean`](Iut/Tripod/TorsionBasis.lean), from the division-polynomial
  theory of [`Iut/Torsion/`](Iut/Torsion/), see below); the stable reduction of `E_λ/F_λ` at
  every finite place
  ([`StableOdd.lean`](Iut/Tripod/StableOdd.lean), [`StableTwo.lean`](Iut/Tripod/StableTwo.lean):
  the Legendre model and its twist `E_{1/λ}` at the odd places, Raynaud's criterion for the
  rational `3`-torsion at the places over `2`, see the honesty boundary), and that
  `F_λ/ℚ(j)` is Galois of degree prime to `ℓ ≥ 7` is proved in
  [`Galois.lean`](Iut/Tripod/Galois.lean); the remaining
  facts of Corollary 2.2 as the `Prop` structure `CurveFactsProp` (the cyclic-subgroup
  bound of [GenEll] Lemma 3.5 for `ℓ ≥ 7` under (P2), away from `2`:
  `Iut.Tripod.CyclicBoundOddHyp`, **proved** as `Iut.Tripod.cyclicBoundOdd` in
  [`CyclicIsogeny.lean`](Iut/Tripod/CyclicIsogeny.lean) from [GenEll] Lemma 3.2(i) at the odd
  multiplicative places (`Iut.EllipticCurveData.ModEllRepData.comap_bcKR_eq_graphLineAt`,
  [`CyclicTorsion.lean`](Iut/Tripod/CyclicTorsion.lean),
  [`CyclicLocal.lean`](Iut/Tripod/CyclicLocal.lean)) and the isogeny estimate by the product
  formula for Vélu ratios ([`CyclicPoints.lean`](Iut/Tripod/CyclicPoints.lean),
  [`CyclicGain.lean`](Iut/Tripod/CyclicGain.lean), [`CyclicTate.lean`](Iut/Tripod/CyclicTate.lean),
  [`TorsionNewton.lean`](Iut/Tripod/TorsionNewton.lean),
  [`CyclicArch.lean`](Iut/Tripod/CyclicArch.lean); see the honesty boundary)
); the finiteness of the points whose
  once-punctured curve has no core ([CanLift] Prop 2.7, `Iut.Tripod.coreFiniteness` from
  `Iut.Anabelian.hasCore_oncePunctured` and the `j`-invariant of the Legendre curve,
  [`Core.lean`](Iut/Tripod/Core.lean)), the height comparison
  `(1/6)·log q_∀ ≈ h(λ)` of IUT IV Cor 2.2(i) / [GenEll] Prop 3.4
  (`Iut.Tripod.legendreHeight`, [`Height.lean`](Iut/Tripod/Height.lean): `log q_∀(E_λ)` is
  the finite part of the Weil height of `j(λ) = 256(λ²−λ+1)³/(λ²(λ−1)²)` by stable reduction
  and the invariance of the finite part of the height under finite extensions, and
  `h_fin(j) = 6·h(λ) + O(d)` on a compactly bounded subset by the ultrametric inequality
  place by place, with explicit constants `log 2/3` and `c|V| + c + log 2/3`), the `2`-adic
  bound (`Iut.Tripod.twoAdicBound`, with `B = 4c` on `CompactlyBounded` sets), the conductor
  comparisons `log-cond_{F_tpd} ≤ log-cond(λ) ≤ log-cond_{F_tpd} + log 2ℓ`
  (`logCondGe`, `logCondLe`, [`TwoAdic.lean`](Iut/Tripod/TwoAdic.lean),
  [`LogCond.lean`](Iut/Tripod/LogCond.lean)) and the `SL₂`-image lemma of [GenEll]
  Lemma 3.1(iii) (`Iut.Tripod.sl2Image`, from the general
  `Iut.EllipticCurveData.sl_le_range_of` of
  [`Iut/Concrete/SL2Image.lean`](Iut/Concrete/SL2Image.lean): under (P2), (P4), (P5) the
  Tate parameter at a bad place is an `ℓ`-th power in the completion of `F(E[ℓ])`, so `ℓ`
  divides a ramification index, hence `|Gal(F(E[ℓ])/F)|`; Cauchy's theorem gives a
  transvection in the image, which stabilizes no line by (P4), and such a subgroup of
  `GL₂(𝔽_ℓ)` contains `SL₂(𝔽_ℓ)`, [`Iut/Tripod/SL2Generation.lean`](Iut/Tripod/SL2Generation.lean))
  are **proved**. These were audited for satisfiability with the repository's exact
  normalisations; the audit forced two corrections recorded in the honesty boundary (the
  reduction predicates up to a change of variables, and the restriction of the
  cyclic-subgroup bound to `ℓ ≥ 7`).
* [`TpdGalois.lean`](Iut/Tripod/TpdGalois.lean), [`TpdRamIdx.lean`](Iut/Tripod/TpdRamIdx.lean),
  [`Tower.lean`](Iut/Tripod/Tower.lean) —
  `ℚ(λ)/ℚ(j)` is Galois of degree `≤ 6` (`ℚ(λ)` is the splitting field over `ℚ(j)` of the
  sextic `256(X² − X + 1)³ − j·X²(X − 1)²`, whose roots are `λ, 1−λ, 1/λ, 1/(1−λ),
  λ/(λ−1), (λ−1)/λ`), `ℚ(λ)/ℚ(j)` has ramification index `≤ 2` at every place where `j` is
  non-integral, in particular over `V_mod^bad` (`Iut.Tripod.relRamIdx_tpd_le_two`: the
  inertia group acts freely on the two roots congruent to a root of positive valuation),
  and the tower arithmetic `Iut.TowerArithmetic` of the Θ-data of a
  point (`towerArithmetic_of_towerLocalHyp`) from the local facts
  `Iut.Tripod.TowerLocalHyp` (the three fields of `Iut.TowerLocalFacts` for the curves of
  the tripod), which are theorems (`Iut.Tripod.towerLocalHyp`,
  [`TowerFacts.lean`](Iut/Tripod/TowerFacts.lean), [`TameTwo.lean`](Iut/Tripod/TameTwo.lean)).
  The earlier hypothesis quantified the tower arithmetic over *all* Θ-data of
  the model, which is false (Step (ii) fails for `F` replaced by `F(√p)`, `p` large); it
  is now assumed only in the form of the local facts for the constructed data.

Final statement: the only hypothesis is the variant `h312 : Iut.Cor312VariantHolds` (which
ranges over exactly the Θ-data of IUT I, Definition 3.1 — the variant is never strengthened);
conclusion `tripodTheory.StatementII`. The prime-counting bound of
Proposition 1.6 is supplied by `Iut.primeCountingBoundExplicit`.
`StatementI` (all hyperbolic curves) additionally needs heights on curves and the
coverings of [GenEll] Theorem 2.1, which remain in genl's scope.

### The classical ABC conjecture (`Iut/Abc/Classical.lean`, `Iut/Tripod/ClassicalAbc.lean`)

`Iut.ClassicalABC` is the classical statement: for every `ε > 0` there is `C` with
`c ≤ C · rad(abc)^{1+ε}` for all coprime positive integers `a + b = c`
(`rad` = Mathlib's `UniqueFactorizationMonoid.radical`); `Iut.ClassicalABCInt` is the
symmetric form over `ℤ` (`a + b + c = 0`, bounding `max(|a|, |b|, |c|)`), and
`Iut.classicalABC_iff_int` proves the two equivalent.

Our `ClassicalABC` is proved equivalent to formal-conjectures' `ABC.abc` and
`ABC.abc.variants.lt_constant_mul` (verbatim copies) in
[`Iut/Abc/FormalConjectures.lean`](Iut/Abc/FormalConjectures.lean):
`Iut.classicalABC_iff_abc`, `Iut.classicalABC_iff_ltConstantMul`, and likewise
`Iut.classicalABC_iff_qualityVariant` for `ABC.abc.variants.quality`; hence
`Iut.formalConjecturesABC_of_variant : Cor312VariantHolds → FormalConjecturesABC.abc`. The
comparator challenge (see [Comparator](#comparator)) states this implication with their
`ABC.abc` verbatim.

* `Iut.Tripod.classicalABC_of_statementI : tripodTheory.StatementI → ClassicalABC`
  (**proved**; via `classicalABCInt_of_statementI`): for `λ = −a/c ∈ ℚ` of degree `1`,
  `htCan λ ≥ log max(|a|, |c|)`, `logDiff λ = 0` (`disc ℚ = 1`) and
  `logCond λ ≤ log rad(abc)`.
* `Iut.Tripod.statementI_of_statementII` — [GenEll] Theorem 2.1 (ii) ⇒ (i) for the tripod
  (genuine height theory of curves, `Genl.Curves`). `StatementII` alone does not yield the
  classical form: the points `a/c` with `a ≪ c` leave every compactly bounded subset (the
  archimedean bound on `|log|λ|_∞|`).
* **`Iut.classicalABC_of_variant (h312 : Cor312VariantHolds) : ClassicalABC`**
  ([`Iut/MainTheorem.lean`](Iut/MainTheorem.lean)) — the main theorem. `h312` is the variant
  for the concrete variant data of every `D : InitialThetaData`, stated about the genuine
  objects: the arithmetic étale fundamental group `Orbicurve.genuinePi1` of the model
  orbicurves with Mochizuki's `k`-cores `genuineHasCore` and the tempered group
  `Orbicurve.temperedPi1` of `lana-agents/tempered-fundamental-groups` with its comparison
  `Orbicurve.tempToEtale`. [CanLift] Prop. 2.7 over every field of characteristic `0` is the
  **theorem** `Iut.Anabelian.canLift27 : AffOrbicurve.CanLift27`: the complex case
  `OrbicurveCores.U2.canLift27C` (`lana-agents/orbicurve-cores`: Takeuchi's classification,
  Margulis' commensurator theorem for once-punctured torus groups, uniformisation from
  `lana-agents/oka`, and the comparison of algebraic and analytic cores) descended by
  `AffOrbicurve.canLift27_of_complex` (`lana-agents/pi1`). `#print axioms` shows `propext`,
  `Classical.choice`, `Quot.sound` only.
  **Boundary:** the tempered group is defined through integral models; at the places of the
  Θ-data it is identified with André's tempered group (`Iut.LocalThetaData.pivBadEquivAndre`,
  from `andreEquiv'` in the tempered repository, unconditional); in
  characteristic `p` the genuine étale group is a documented junk value (all Θ-data live
  over fields of characteristic `0`).

### Division polynomials and the torsion of elliptic curves (`Iut/Torsion/`)

Mathlib defines the division polynomials `ψₙ` of a Weierstrass curve and their degrees, but
not their relation to the multiples of a point. For a curve `y² = x³ + a₂x² + a₄x + a₆`
(`a₁ = a₃ = 0`) over a field of characteristic `≠ 2`, `Iut.Torsion.good`
([`EDS.lean`](Iut/Torsion/EDS.lean)) proves by a strong induction along the doubling
recursions of the normalised elliptic divisibility sequence that, for every nonsingular
point `P = (x, y)` and every `n`, `ψₙ(P) = 0` iff `nP = 0`, and otherwise
`x(nP) ψₙ(P)² = x ψₙ(P)² − ψₙ₊₁(P) ψₙ₋₁(P)` (i.e. `x(nP) = Φₙ(x)/ψₙ(P)²`) and
`ψ₂(nP) ψₙ(P)⁴ = ψ₂ₙ(P)`; the step reduces to fixed identities of the group law
([`Identities.lean`](Iut/Torsion/Identities.lean), proved by computer-generated
`linear_combination` certificates). Over an algebraically closed field of characteristic `0`
the fibres of the multiplication by `n` are counted by the roots of `Φₙ − x₀ ΨSqₙ`
([`Count.lean`](Iut/Torsion/Count.lean)): `|E[n]| = n²` (`Iut.Torsion.card_torsionBy_eq_sq`)
and `E[ℓ] ≅ (ℤ/ℓ)²` for primes `ℓ` (`Iut.Torsion.torsionBasis`).

## Anabelian model strand (`Iut/Anabelian`)

The anabelian objects of the Θ-data (taxis
[#276](https://taxis.lana.merten.dev/issues/276),
[#279](https://taxis.lana.merten.dev/issues/279)):

* [`Model.lean`](Iut/Anabelian/Model.lean) — model orbicurves `(E, ℓ, M, ±)` standing for
  `(E/M) ∖ (E[ℓ]/M)` and its `±`-quotient (the only shapes IUT I, Definition 3.1 uses);
  covers induced by `[n]`, base change, cusps `E(k)[ℓ]/M` (mod `±`), the rank-one
  quotient, the `±`-quotient cartesian squares, the types `(1, ℓ-tors)`,
  `(1, ℓ-tors)^±`.
* [`Genuine/`](Iut/Anabelian/Genuine), [`GenuineEtale.lean`](Iut/Anabelian/GenuineEtale.lean),
  [`CanLift.lean`](Iut/Anabelian/CanLift.lean) — the genuine arithmetic étale fundamental
  groups `Orbicurve.genuinePi1` of the model orbicurves (from `lana-agents/pi1`), the open
  immersions `genuinePi1Cover` induced by covers, the genuine `k`-cores `genuineHasCore`
  of [CanLift], §2 (invariant under covers, `genuineHasCore_iff_of_cover`), and [CanLift],
  Proposition 2.7 (`canLift27`, `hasCore_oncePunctured`).
* [`Tempered.lean`](Iut/Anabelian/Tempered.lean) — the tempered fundamental groups
  `Orbicurve.temperedPi1` (integral-model construction of
  `lana-agents/tempered-fundamental-groups`) with the continuous comparison
  `Orbicurve.tempToEtale` to `genuinePi1`.
* [`TemperedAndre.lean`](Iut/Anabelian/TemperedAndre.lean),
  [`AdicCompletion.lean`](Iut/Anabelian/AdicCompletion.lean) — André's tempered group
  `Orbicurve.andrePi1` of the same presentation and `Orbicurve.temperedEquivAndre :
  X.temperedPi1 ≃ₜ* X.andrePi1` (Theorem A, `andreEquiv'`) over a field of characteristic `0`
  whose canonical valuation is a complete DVR with perfect residue field of mixed
  characteristic; this holds for every completion `K_v` of a number field at a finite place
  (`O_v` is `𝔪`-adically complete, henselian, with finite residue field, and is the canonical
  valuation by F. K. Schmidt). At the places of the Θ-data: `LocalThetaData.pivBadEquivAndre`
  ([`AndreLocal.lean`](Iut/Cor312/ThetaData/AndreLocal.lean)).
* [`TateTheoremB.lean`](Iut/Cor312/ThetaData/TateTheoremB.lean) — the normal form of the Tate
  curves (`Iut.TateParameter.exists_normalForm`) and Theorem B of the tempered repository for
  them (`Iut.tateOrbicurve_nondegenerate`, `Iut.InitialThetaData.tate_nondegenerate`), for the
  geometric presentation of `(E_q, ℓ, M, ±)`; see the honesty boundary.
* [`Local.lean`](Iut/Anabelian/Local.lean) — over a valued field: the kernel of
  reduction and the **graph line** `E(k)[ℓ] ∩ E₁(k)` (= `μ_ℓ` under Tate
  uniformization), the **canonical generators** `q^{±1/ℓ}` of the graph quotient
  (`ℓ·v(x(P)) = -v(j)` in minimal models), split multiplicative reduction, the type
  `(1, ℤ/ℓℤ)^±`, theta-root models and the canonical graph cusp.
* [`Torsion.lean`](Iut/Anabelian/Torsion.lean), [`Linear.lean`](Iut/Anabelian/Linear.lean),
  [`Existence.lean`](Iut/Anabelian/Existence.lean) — the ℓ-torsion is rational over
  `K = F(E[ℓ])`; `SL₂(𝔽_ℓ)` acts transitively on (line, generator of the quotient) pairs;
  **`Iut.AdmissiblePrimeData.orbicurveData`, `localThetaData`**: `C̲_K = (E_K, ℓ, ⟨e₁⟩, ±)`,
  `ε = e₂ mod ⟨e₁⟩`, and at each bad place a place of `K` chosen through `SL₂(𝔽_ℓ)` so that
  the graph line is `⟨e₁⟩` and the canonical generators are `±e₂` — the mechanism of (P7) in
  the proof of IUT IV, Corollary 2.2.
* [`PlacesOver.lean`](Iut/Cor312/ThetaData/PlacesOver.lean),
  [`TateStructure.lean`](Iut/Cor312/ThetaData/TateStructure.lean),
  [`TateFamily.lean`](Iut/Cor312/ThetaData/TateFamily.lean),
  [`TateTorsion.lean`](Iut/Anabelian/TateTorsion.lean),
  [`LocalInputs.lean`](Iut/Anabelian/LocalInputs.lean) — the arithmetic inputs of the
  existence proof, all proved: places of `K` over `F_mod`, the Galois action on places and
  decomposition groups; and, from the Tate uniformizations carried by the Θ-data
  (`InitialThetaData.tate`: Tate parameter, model change, uniformization pinned by the
  coordinates of the Tate parametrization, Galois-equivariant), the ℓ-torsion of the Tate
  curve (`|E(K_w)[ℓ]| ≤ ℓ²`, graph line = kernel of the residue homomorphism to `ℤ/ℓℤ`,
  canonical generators `±q^{1/ℓ}`), hence the rationality of the local ℓ-torsion, the
  graph line of order `ℓ` and the canonical cosets at the bad places.

* [`VariableChangePoint.lean`](Iut/Cor312/ThetaData/VariableChangePoint.lean),
  [`UltrametricSqrt.lean`](Iut/Cor312/ThetaData/UltrametricSqrt.lean),
  [`ReductionNorm.lean`](Iut/Cor312/ThetaData/ReductionNorm.lean),
  [`TateIsomorphism.lean`](Iut/Cor312/ThetaData/TateIsomorphism.lean),
  [`TateStructureOfIso.lean`](Iut/Cor312/ThetaData/TateStructureOfIso.lean),
  [`TateStructureUnique.lean`](Iut/Cor312/ThetaData/TateStructureUnique.lean),
  [`TateStructureTransport.lean`](Iut/Cor312/ThetaData/TateStructureTransport.lean),
  [`GalCompletion.lean`](Iut/Cor312/ThetaData/GalCompletion.lean),
  [`BadPlaceNorm.lean`](Iut/Cor312/ThetaData/BadPlaceNorm.lean),
  [`TateFamilyGalois.lean`](Iut/Cor312/ThetaData/TateFamilyGalois.lean),
  [`TateFamilyOfSplit.lean`](Iut/Cor312/ThetaData/TateFamilyOfSplit.lean) — **Tate's
  theorem and the Tate family, proved** (taxis #1582): points along changes of variables
  form a group isomorphism; Hensel's lemma for square roots; Mathlib's reduction classes
  read as norm conditions on the completion; an elliptic curve over a complete ultrametric
  field with `‖2‖ = 1` and split multiplicative reduction is a Tate curve `E_q` after a
  change of variables (short normal forms with equal `j` differ by a scaling whose square
  is `c₄c₆(E)/c₄c₆(E_q)` up to squares, a unit that is a square modulo the maximal ideal
  because `−c₄c₆` is the discriminant of the tangent quadratic at the node); Tate
  structures on such curves, their uniqueness up to sign (`Aut(E_q) = ±1`) and transport
  along isometric isomorphisms; the isometry `K_w ≃ K_{σw}` extending `σ ∈ Gal(K/F)`; and
  the Galois equivariance of the graph lines and canonical generators, which holds for any
  choice of Tate structures by uniqueness. The Tate family of the Θ-data is
  **constructed** (`EllipticCurveData.tateFamily`, `Iut.tateFamilyOfTorsion`) from the
  multiplicative reduction of `E` at the places of `F` over `V_mod^bad` and the rationality
  of the ℓ-torsion over `K = F(E[ℓ])`, with no further input: the reduction at a place `w`
  of `K` is split because `−c₄c₆` is a square in `K_w`
  ([`SqrtAtBadPlace.lean`](Iut/Cor312/ThetaData/SqrtAtBadPlace.lean)) — in
  `K' = K(√(−c₄c₆))` ([`QuadraticExtension.lean`](Iut/Cor312/ThetaData/QuadraticExtension.lean))
  the curve is a Tate curve over the completion at a place `w'` over `w`; if the conjugation
  fixes `w'` it acts on that completion fixing the curve and all its ℓ-torsion, so by the
  sign theorem ([`TateSign.lean`](Iut/Cor312/ThetaData/TateSign.lean): an isometric
  automorphism fixing all the ℓ-torsion fixes the Tate structure, hence a square root of
  `−c₄c₆`) it would fix `√(−c₄c₆)`, which it negates; otherwise `w` splits in `K'`, the
  residue degree is `1` ([`ValuationTransfer.lean`](Iut/Cor312/ThetaData/ValuationTransfer.lean):
  valuations along extensions of number fields, `Σ e f = [K' : K]`), `−c₄c₆` is a square
  modulo `w`, and Hensel's lemma applies. In
  tate-curves-theta (now at `ca6c227`) the hypothesis `‖12‖ = 1` of the Tate uniformization
  was weakened to `‖2‖ = 1 ∧ 12 ≠ 0` (residue characteristic `3` occurs in `V_mod^bad`), and
  the naturality of the Tate coordinates under base change was added.

Interface amendments made for this (recorded on taxis #1453): the "lies over" relation on
finite places is the prime-ideal relation (the absolute-value form of the delivered
statement was only satisfiable at unramified split primes); `IsTypeOneZModPM`,
`IsThetaRootModel` and `canonicalGraphCusp` take a Tate structure on the local orbicurve
over a complete rank-one valued field, and the local theta data carry the chosen Tate
structures (`tateX`, `tateC`); the Θ-data carry the Tate uniformizations at the places of
the torsion field (`InitialThetaData.tate`).

No interface of the model remains: the statement layer refers to the genuine objects
directly. The former residual interfaces `EtalePi1Theory` (étale `π₁`, open immersions,
cores, [CanLift] Prop 2.7) and `TemperedPi1Theory` (tempered `π₁` with its comparison) are
replaced by `Orbicurve.genuinePi1`/`genuinePi1Cover`/`genuineHasCore`/`canLift27`
([#1527](https://taxis.lana.merten.dev/issues/1527)) and
`Orbicurve.temperedPi1`/`tempToEtale` ([#1528](https://taxis.lana.merten.dev/issues/1528));
see the honesty note on the tempered group above.

## The wall, Milestone 1 (`Iut/Wall`)

A formulation of the wall of the LANA interim report (July 2026), the equation (9-1)
`η_q = η^anab_S` of its §9.2, on top of the concrete container (taxis
[#1450](https://taxis.lana.merten.dev/issues/1450)); see [`Iut/Wall/README.md`](Iut/Wall/README.md).
The modules are not imported by the comparator challenge. The wall is a `Prop`
(`Iut.Wall D A` for an η-algorithm interface `A : Iut.Wall.EtaAlg D`), never assumed.

* `Iut.Wall.variant_of_wall : Wall D A → Corollary312Variant (concreteVariantData D)`, and
  `Iut.Wall.classicalABC_of_wall`.
* Checks: the numerical form of (9-1) is equivalent to the variant
  (`Iut.Wall.numericalWall_iff`); an interface instance with `η^anab = η_q` exists iff the
  variant holds (`Iut.Wall.exists_isTrivial_iff`, `Iut.Wall.exists_wall_iff`), so the interface
  does not exclude the trivial solution; on the identified-copies model the wall is exactly
  `(s − 1)·|log(q)| ≤ log-vol(hull(VC(I)))`, `s = (1² + ⋯ + ℓ*²)/ℓ*` (`Iut.Wall.wall_idAlg_iff`;
  the (Ind3)-choices range over the holomorphic hull `hull(VC(I))`, IUT's container, IUT III,
  Corollary 3.12, Step (xi-d)–(xi-f); the no-hull wall `Iut.Wall.SSIneqNoHull` is kept,
  `Iut/WallEquiv/VcI.md`).

## Arakelov degrees and log-volumes (`Iut/Arakelov`, roadmap P14)

Arithmetic line bundles on number fields and the Arakelov degree as a sum of local
contributions, and the comparison of IUT III, Proposition 3.9(iii) for the concrete container.
Not imported by the comparator challenge.

* `Iut/Arakelov/LineBundle.lean`: `Iut.Arakelov.ArithLineBundle K` (idelic description:
  `a_w ∈ K_w^×`, almost all units, and metrics `r_v > 0` at the archimedean places), `deg`
  (`−Σ_w log‖a_w‖_w − Σ_v mult(v)·log r_v`, Mathlib's product-formula normalizations),
  `degNorm = deg/[K : ℚ]`; `deg_mul`, `deg_pow`, the product formula `deg_principal`
  (from `NumberField.prod_abs_eq_one`), independence of the section `deg_mul_principal`,
  the ideal-norm comparison `finsum_finDeg_principal_eq_absNorm`, and `degNorm_eq` (weights
  `[K_w : ℚ_p]/[K : ℚ]` times `ord_p`).
* `Iut/Arakelov/Container.lean`: scalings `scale D a lab O` of the integral structure of the
  concrete container by idelic data `(b_v)_v` (`ScalingDatum`); the log-volume is
  `−(1/ℓ*)·Σ_i sectDeg (a i)` (`logVol_scale_integral`), and for `F_mod`-rational data
  `sectDeg b = deg(L_b)/[K : ℚ]` (`ScalingDatum.degNorm_toBundle`), so
  `log-vol((b_v·𝒪_v)_v) = −deg(L_b)/[K : ℚ]` (`logVol_scaleConst_eq_neg_degNorm`,
  `logVol_scale_integral_eq_degNorm`; IUT III, Proposition 3.9(iii)).
* `Iut/Arakelov/QPilot.lean`: the `q`-divisor `qDivisor D` on `F` with
  `degNorm_qDivisor : deg/[F : ℚ] = log(q)`, hence
  `lhs_eq_neg_degNorm_qDivisor : (qPilot D).lhs = −(1/2ℓ)·deg(q-divisor)/[F : ℚ]`; the
  `q`-pilot divisor `qPilotBundle D` on `K` (`degNorm_qPilotBundle_eq`: base change by
  `q_v^{2ℓ} = q_w`), `logVol_qRegion_eq_neg_degNorm`, and the theta values
  `logVol_lgp_integral_eq_degNorm : log-vol(LGP·O) = −(1/ℓ*)·Σ_j deg(q^{j²})/[K : ℚ]`.
* `Iut/Arakelov/FractionalIdeal.lean`: the fractional ideal `I(L) = ∏_w 𝔭_w^{ord_w(a_w)}`
  (`ArithLineBundle.fracIdeal`, `FractionalIdeal (𝓞 K)⁰ K`) of every bundle, with
  `count_fracIdeal` (`ord_𝔭(I(L)) = ord_w(a_w)`), `finsum_finDeg_eq_log_absNorm` (finite part of
  the degree `= log N(I(L)) = −log N(I(L)⁻¹)`, the lattice of `L` being `I(L)⁻¹`),
  `deg_eq_log_absNorm`, `fracIdeal_mul`, `fracIdeal_principal : I(principal x) = (x)`; the
  arithmetic Picard group `ArithPic K` (bundles modulo isomorphism / principal bundles), with
  the degree `ArithPic.deg` well defined by the product formula and the ideal class
  `ArithPic.idealClass : ArithPic K → ClassGroup (𝓞 K)` (principal bundles map to `1`).
* `Iut/Arakelov/ArchScaling.lean`: archimedean metrics in the container. `FullScalingDatum`
  (a `ScalingDatum` plus `r_v > 0` at the infinite places) and `fullScale D a lab S` (the
  archimedean packets scaled by `r_v`, `μ^log(r·B_I) = log r`); with the archimedean section
  average `sum_infPlaceWeight_comap` (from `∑_{v ∣ u} [K_v : ℝ] = [K : k]·[k_u : ℝ]`,
  `sum_mult_comap_eq`), `logVol_fullScaleConst_eq_neg_degNorm :
  log-vol((b_v·𝒪_v), (r_v·B_v)) = −deg(L)/[K : ℚ]` including the archimedean part; and the
  product formula on regions (IUT III, Proposition 3.9(iii)): for `x ∈ F_mod^×` with diagonal
  image `diag x hx`, `logVol_fullScale_mul_diag` (scaling `F_mod`-rational data further by `x`
  does not change the log-volume) and `logVol_fullScale_diag : log-vol(x·O) = log-vol(O) = 0`.

## The étale theta function (`Iut/EtaleTheta`, roadmap P16)

The algebraic and Kummer-theoretic content of [EtTh] (Mochizuki, *The étale theta function and
its Frobenioid-theoretic manifestations*), §§1–2; see
[`Iut/EtaleTheta/README.md`](Iut/EtaleTheta/README.md) for milestones, scope decisions and the
research-level remainder. Not imported by the comparator challenge.

* `Theta.lean`: `Θ̈(Ü) = Ü·θ(-Ü²) = ∑ (-1)ⁿ q^{n(n+1)/2} Ü^{2n+1}` on the theta covering
  `Ÿ → Y → X` (recorded by its deck actions on `Ü`), its functional equations
  `etaleTheta_inv`, `etaleTheta_neg`, `etaleTheta_zpow_sqrt_mul` ([EtTh], Prop. 1.4(ii)) and
  zeros (`etaleTheta_eq_zero_iff`).
* `KummerClass.lean`: the étale theta class on points and germs — [EtTh], Prop. 1.5(iii) in
  `H¹_cont(G_K, μ_n)` and `H¹_cont(G_K, Ẑ(1))` (`kummer_etaleTheta_zpow_sqrt_mul`), the
  `O^×`-indeterminacy, and Prop. 1.4(iii) on decomposition groups
  (`decomposition_kummer_etaleThetaGerm`).
* `ThetaValues.lean`: `Θ̈(√-1·q^{j/2}) = q^{-j²/2}·Θ̈(√-1)` (`etaleTheta_sqrtNeg_zpow`), IUT's
  normalized `Θ_v` and its `ℓ`-th roots (`pow_eq_thetaV_iff`), Kummer classes of theta values,
  and the algebraic core of the rigidity of scalar multiples.
* `Heisenberg.lean`, `MonoTheta.lean`, `DiscreteRigidity.lean`: the theta group and its
  commutator pairing (`commutator_eq_theta`, [EtTh], Prop. 2.12(i); `cyclotomicRigidity`), theta
  sections of cyclotomic envelopes and mono-theta environments ([EtTh], Def. 2.13;
  `thetaClassSubgroups_eq_iff`), and discrete rigidity ([EtTh], Prop. 2.15, completely).
* `Wall.lean`: the LGP theta values `q_v^{j²}` of `Iut/Wall` are the `ℓ`-th roots of the theta
  values `Θ_v(√-1·q^{j/2})` (`qroot_pow_ell_mul_thetaRatio`, `pow_eq_thetaRatio_inv_iff`).

## Hodge theaters (`Iut/HodgeTheater`, roadmap P18)

Prime-strips, bridges and `Θ^{±ell}NF`-Hodge theaters of IUT I, §4–§6, built from initial Θ-data
and the Frobenioids of `Iut/Frobenioid` (P15); see
[`Iut/HodgeTheater/README.md`](Iut/HodgeTheater/README.md) for milestones, scope decisions (the
anabelian reconstruction of the labels is P17) and simplifications. Not imported by the comparator
challenge.

* `Labels.lean`, `Procession.lean`: `F_ℓ^*`, `|F_ℓ|`, `F_ℓ^{⋊±}` (cardinalities `ℓ*`, `ℓ±`, `2ℓ`),
  `F_ℓ^±`-groups and -torsors and their isomorphism torsors; the processions `S^*_j`, `S^±_t`
  (IUT I, Propositions 4.11, 6.9), and the standard procession of the container as the
  `±`-label procession.
* `Bridge.lean`, `PmBridge.lean`, `Gluing.lean`: `D-NF-`, `D-Θ-`, `D-Θ^±-`, `D-Θ^ell`-bridges and
  `D-ΘNF-`, `D-Θ^{±ell}`-Hodge theaters (label layer) with IUT I, Propositions 4.8, 4.9, 6.6(i)–(iv),
  6.7, 6.8.
* `PrimeStrip.lean` (and `Iut/Frobenioid/Arch.lean`): `D`-, `D^⊢`-, `F`-, `F^⊢`-, `F^{⊢×μ}`-,
  `F^⊩`-prime-strips as isomorphs of models built from `D`; `HodgeTheater.lean`: `Θ^{±ell}NF`-Hodge
  theaters (`ThetaPmEllNFHT D`, `ofData D`).
* `Wall.lean`: the multi-container model of the wall with actual Hodge theaters as sides
  (`theaterModel`, `wall3_theaterModel_iff : Wall3 ↔ SSIneq D`).

## The Θ-link (`Iut/ThetaLink`, roadmap P19)

Gaussian and `q`-pilot monoids, `F^{⊩▶×μ}`-prime-strips and the `Θ^{×μ}_gau`-/`Θ^{×μ}_LGP`-link
between `Θ^{±ell}NF`-Hodge theaters (IUT II, Corollaries 3.5, 4.10, Definition 4.9; IUT III,
Definition 3.8), with Kummer compatibilities and the place of the Θ-link in the multi-container
model of the wall; see [`Iut/ThetaLink/README.md`](Iut/ThetaLink/README.md) for milestones, scope
decisions and simplifications. Not imported by the comparator challenge.

* `Gauss.lean`: splitting monoids `O^×·g^ℕ` and their splittings (`splitEquiv`), the Gaussian
  monoid of the theta values `q_v^{j²}` and the `q`-pilot monoid at a bad place, the Θ-link on
  monoids (`gaussLink`, the identity at the label `1` only), value profiles (`isValueProfile_iff`,
  `gauss_pow_eq`), degrees (`avgDeg_gaussGen`: factor `s`).
* `PrimeStrip.lean`, `Link.lean`: `RlfMuStrip` (unit portion `F^{⊢×μ}` + realified value-group
  line); `ThetaLinkIso H₁ H₂`, the full poly-isomorphism `†F^{⊩▶×μ}_gau ≅ ‡F^{⊩▶×μ}_Δ`:
  nonempty, `unitEquiv` (its indeterminacy is exactly the unit portion), value part unique and
  rescaling degrees by `1/s` (`val_apply`), compatible with isomorphisms of theaters (`congr`);
  the pilot objects of `C^⊩` are related only by the scaling `1/s` (`scaling_iff`).
* `Kummer.lean`: the unit portion is Kummer compatible; the value-group portion is Kummer
  compatible at a label `j` iff `ζ·q^{j²−1}` is an `n`-th power (`kummer_gauss_compat_iff`).
* `Wall.lean`: Θ-linked chains with log-shell compatible Kummer identifications
  (`LinkedChain`): distortion `0` along every Θ-link and wall along the Θ-links `↔ SSIneq D`
  (`LinkedChain.answer`); the drifting M3 rows are not of this form.

## The log-link and the log-theta-lattice (`Iut/LogLink`, roadmap P20)

Local log-links (non-archimedean and archimedean), the log-Kummer correspondence, LGP-monoids,
the log-theta-lattice and Theorem 3.11 as a statement (IUT III, Definition 1.1, Propositions 1.2,
1.3, 3.4, 3.5, 3.10(ii), Definition 1.4, Theorems 1.5, 3.11), with the derivation of P19's
log-shell compatibility and the formal chain "Theorem 3.11 + Step (xi) ⇒ ABC"; see
[`Iut/LogLink/README.md`](Iut/LogLink/README.md). Not imported by the comparator challenge.

* `Local.lean`: the logarithm as a homomorphism on the principal units (`logHom`), local
  log-links (`LocalLogLink`) and their holomorphic log-shells, Kummer non-compatibility,
  unit-induced identifications preserve log-shells (`image_logShell_of_unitInduced`).
* `Column.lean`: vertical lines (`LogColumn`), upper semi-compatibility (`upperSemiCompat`),
  translation invariance, non-commutation of log-link and Gaussian Θ-link
  (`log_theta_not_commute`).
* `Lattice.lean`: log-links of Hodge theaters (`LogLinkHT`), the lattice (`LogThetaLattice`),
  vertical/horizontal/bi-coricity.
* `Kummer.lean`: `logShellCompat_of_unitInduced` (P19's hypothesis derived from unit-induced
  tensor Kummer data), `unitInducedScaling_negScale`, `LatticeKummer`, zero distortion.
* `Thm311.lean`: `Thm311` (holds in the model, `thm311_model`), `XiPrinciple` (Step (xi), a
  hypothesis), `classicalABC_of_thm311`, `xi_iff_ss` (in the model Step (xi) is `SSIneq D`).
* `Split.lean`: splitting monoids `Ψ⊥ = μ_r·g^ℕ`, local LGP-monoids (IUT III, Proposition
  3.4(ii): `lgpMonoid`, `lgpMonoid_eq`), vertically coric splitting/LGP-monoids (`LGPColumn`,
  `image_perpKummer`, `lgpKummer`), Theorem 3.11(ii)(b) (`LGPColumn.perp_compat`: only roots of
  unity are related by the log-links, and their logarithm is `0`).
* `Arch.lean`: archimedean log-links (`ArchLogLink`, Definition 1.1(ii): `exp` as universal
  covering, homomorphism up to `2πiℤ`), vertical lines `ArchColumn`, upper semi-compatibility and
  surjection at `v ∈ V^arc` (Proposition 3.5(ii)(b)), tensor packets (`tprod_mem_archLogShell`).
* `Global.lean`: Proposition 3.10(ii) (`nonInterference`: `K^× ∩ ∏_v Ψ_log = μ_K`, Kronecker),
  kernel of the divisor maps (`divisor_trivial_iff`), Theorem 3.11(ii)(c) (`globalLogKummer`,
  `fmodLogKummer` for `F_mod` read in the local fields of `V`).
* `Thm311LGP.lean`: LGP-Gaussian lattices (`LGPLattice`), `Thm311LGP` (Theorem 3.11 with (ii)(b),
  (ii)(c) and the archimedean (Ind3)), `thm311LGP_model`; re-check: `xi_iff_ss_lgp`, `answerLGP`
  (Step (xi) is still `SSIneq D`, no new distortion).

## Equivalent formulations of the wall (`Iut/WallEquiv`, next-step 6)

The formulations of the wall — the Scholze–Stix inequality `SSIneq D`, the LANA report's (9-1)
`∃ S, η_q = η^anab_S` (literally on P18 Hodge theaters and P19 Θ-links: `WallEquiv.Lana91`, and on
the BPS layer: `Wall`), its numerical forms, the (xi)-principle, the multi-container walls, the
Corollary 3.12 variant/literal and ABC — with the equivalences proved in the models
(`WallEquiv.wallEquiv`, `wall_iff_ss_of_thetaShift`) and the implications that hold in general
(`variant_of_ss`, `variant_iff`, `classicalABC_of_ss`); table in
[`Iut/WallEquiv/README.md`](Iut/WallEquiv/README.md). Not imported by the comparator challenge.

In IUT Proof Explorer, this directory also contains the eleven modules added by this fork
(listed in [`NOTICE`](NOTICE); see the top-level summary and [`RESEARCH.md`](RESEARCH.md)). The upstream notes [`Iut/WallEquiv/README.md`](Iut/WallEquiv/README.md)
and [`Iut/WallEquiv/VcI.md`](Iut/WallEquiv/VcI.md) predate these modules and are kept unchanged:
where they call the value of the (Ind2)-terms, the sign of `Δ(D)` beyond `≥ 0`, or a global
`0 ≤ V` open, see `WallEquiv.ind2Term_eq`, `WallEquiv.gap_pos`, and
`ContainerAndWall.logVol_hull_vcI_nonneg`.

## Classical number theory for [FrdI] Thm 6.4(iii), (iv) (`Iut/NumberTheory`, FRD64)

Mathlib-only, Mathlib-style (upstream candidates), independent of the rest of `Iut`:

* `SixExponentials/`: zeros of real exponential polynomials
  (`Real.card_zeros_sum_mul_exp_lt`), the interpolation-determinant bound
  (`Matrix.sum_perm_sign_mul_sum_pow_eq_zero`, `Real.abs_det_exp_mul_le`), and the **rational
  six exponentials theorem** `Real.exists_rat_eq_of_rpow_rat` (`p, q, r` multiplicatively
  independent positive rationals, `p ^ u, q ^ u, r ^ u ∈ ℚ` ⇒ `u ∈ ℚ`), following Waldschmidt,
  *Six exponentials Theorem – irrationality*, Resonance (June 2021), with the parameter
  inequality (3) worked out explicitly (`Real.sixExp_param_lt_one`); [FrdI] Lemma 6.5 (i)
  `Real.linearIndependent_log_primes` and (ii) `Real.not_exists_pos_rat_log_div_eq`.
* `KroneckerDensity/` (moved to `local-class-field-theory`,
  `LocalClassFieldTheory/NumberField/KroneckerDensity/`, so that it lies below `curves-jacobian`;
  same declaration names): the Euler product of `NumberField.dedekindZeta` for real `s > 1`
  (`NumberField.hasProd_dedekindZeta`), `Σ_𝔭 N𝔭^{-s} = log 1/(s-1) + O(1)` on `(1, 2]`, and
  Kronecker density of degree-one primes (`NumberField.exists_abs_tsum_degOnePrimes_sub_log_le`);
  splitting lemmas (`NumberField.SplitsCompletely`, `ncard_primesOver_eq_finrank_iff`);
  **Bauer's theorem** `NumberField.le_of_splitsCompletely` (`L/ℚ` Galois, almost every `p` with
  a degree-one prime in `M` splits completely in `L` ⇒ `L ≤ M`), proved from Kronecker density
  only (no Chebotarev); infinitely many completely split primes
  (`NumberField.infinite_setOf_splitsCompletely`, `exists_ncard_primesOver_eq_finrank`).

These are the number-theoretic inputs of the proofs of [FrdI] Thm 6.4(iii), (iv) (Lang's theorem
is used there only in the rational special case; "Tchebotarev" only via Kronecker density and
Bauer). The wiring into `Iut/Frobenioid` is not done yet; (iv) additionally needs Theorem 3.4
for the non-realified global Frobenioid.

## Dependency pins

`lakefile.toml` (Lean and Mathlib `v4.32.0`); `iut`'s own requirements override the pins of its
dependencies:

| Package | Revision |
| --- | --- |
| [`tempered-fundamental-groups`](https://github.com/lana-agents/tempered-fundamental-groups) | `a2415c1` (Theorem A `andreEquiv'`, Theorem B `TateOrbicurve.nondegenerate_of_normalForm`, the double covering `Ÿ → Y`: `TateObject.piYddot`) |
| [`oka`](https://github.com/lana-agents/oka) | `405aadd` (needed by `tempered-fundamental-groups`: Zariski connectedness, `Oka.AlgebraicGeometry.ProjectiveSpace.ZariskiConnected`) |
| [`pi1`](https://github.com/lana-agents/pi1) | `7647d28` (the revisions required by `tempered-fundamental-groups` main) |
| [`heights`](https://github.com/lana-agents/heights) | `f4379db` |
| [`tate-curves-theta`](https://github.com/lana-agents/tate-curves-theta) | `d1fba94` (Kummer classes of theta values and the theta germ, `TateCurvesTheta.Kummer`) |
| [`continuous-kummer-theory`](https://github.com/lana-agents/continuous-kummer-theory) | `98b67df` (inherited from `tate-curves-theta`) |
| [`genl`](https://github.com/lana-agents/genl) | `179e26f` |
| [`orbicurve-cores`](https://github.com/lana-agents/orbicurve-cores) | `21ce4b7` |
| [`belyi`](https://github.com/lana-agents/belyi) | `1d84db9` (also pinned by `heights` and `genl`) |

## Comparator

[`Comparator/Challenge.lean`](Comparator/Challenge.lean) states, for
[`leanprover/comparator`](https://github.com/leanprover/comparator), that the hypothesis of the
main theorem implies the **official** ABC statement of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/1646ca16afd6cc7a693d3bdc9f066c4d3cc01a89/FormalConjectures/Wikipedia/ABC.lean),
their theorem `ABC.abc` (commit `1646ca1`, Apache-2.0), verbatim, as the definition `ABC`:

```lean
namespace ABC

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

open ABC in
def ABC : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

theorem Iut.abc_of_cor312Variant : Iut.Cor312VariantHolds → ABC
```

The body of `ABC` is their statement of `ABC.abc`, with their arguments
`(ε : ℝ) (hε : 0 < ε)` written as `∀ ε : ℝ, 0 < ε →`, and their definition `ABC.radical`,
copied into the challenge. The hypothesis `Iut.Cor312VariantHolds` comes from its defining
module `Iut.Concrete.ThetaRegion`, the challenge's only project import. The challenge therefore
trusts the definitions of the statement vocabulary, but no module of the proof. The audit
`scripts/AuditComparatorChallenge.lean` checks this. `Comparator/Solution.lean` declares the
identical `ABC.radical` and `ABC` (the comparator compares both in full, values included) and
proves the statement with `Iut.formalConjecturesABC_of_variant`.
The trusted closure, the config and how to run the comparator are described in
[`Comparator/README.md`](Comparator/README.md).

## Libraries

| Library | Contents |
| --- | --- |
| `Iut` | Corollary 3.12 variant, its concrete instantiation, and the implication to ABC |
| `Iut4Sec1` | IUT IV, Section 1 |
| `Challenge` / `Solution` | Comparator roots for the main theorem (separate environments) |

Lean 4 project pinned to `leanprover/lean4:v4.32.0` with Mathlib at `v4.32.0`.

## Build and audits

Install [elan](https://github.com/leanprover/elan); it selects the Lean version pinned by
`lean-toolchain`. Then run from the repository root (set `XDG_CACHE_HOME="$PWD/.cache-home"` if `$HOME` is read-only):

```bash
export XDG_CACHE_HOME="$PWD/.cache-home"
lake exe cache get
lake build --wfail
./scripts/shell_lint.sh --ratchet
./scripts/check_comparator_signature.sh
./scripts/audit_trust.sh
./scripts/audit_axioms.sh
git diff --check
```

The challenge contains one reviewed proof placeholder, for its only theorem. The trust and
axiom audits check the public project modules, the Solution theorem and the challenge's
trusted import closure separately. The challenge/solution pair is checked with
[`leanprover/comparator`](https://github.com/leanprover/comparator) using
`Comparator/config.json`, which permits only the standard axioms; this was confirmed on
2026-10-10 (`Your solution is okay!`). See [`Comparator/README.md`](Comparator/README.md).

## Validation

`.orchestra/` tells the agent harness how to prepare the environment and how to check that
a change is complete:

* `before.sh` warms the Mathlib build cache before work starts.
* `validation.sh` checks the worktree is clean, that every `.lean` file is imported
  (`lake exe mk_all --check`, for both `Iut` and `Iut4Sec1`), and that everything builds with
  warnings as errors (`lake build --wfail`).

Run it locally with `bash .orchestra/validation.sh`.

In IUT Proof Explorer, `./scripts/cloud_ci.sh` runs the whitespace check of the changes and then `validation.sh`, in a Claude cloud session before each merge. It replaces GitHub Actions, whose workflow now runs only when started by hand.

A cloud session starts from an empty container, so `./scripts/lake_cache.sh ci` wraps `cloud_ci.sh`: it restores the build outputs of the LANA dependencies and of Iut from an object store, runs the gates, and saves the outputs again when they pass. Lake rebuilds only the modules whose inputs changed. The store is named by `IUT_LAKE_CACHE_URL` in the cloud environment; without it the wrapper runs `cloud_ci.sh` alone. A pull request that used the store records the commit the outputs came from, and a release is checked without it.

## Tracker

Work is tracked in taxis: [#1](https://taxis.lana.merten.dev/issues/1) (programme umbrella); implication strand [#1449](https://taxis.lana.merten.dev/issues/1449): [#3](https://taxis.lana.merten.dev/issues/3), [#1451](https://taxis.lana.merten.dev/issues/1451), [#1453](https://taxis.lana.merten.dev/issues/1453), [#1454](https://taxis.lana.merten.dev/issues/1454), [#1455](https://taxis.lana.merten.dev/issues/1455); statement strand: [#33](https://taxis.lana.merten.dev/issues/33), [#34](https://taxis.lana.merten.dev/issues/34), [#35](https://taxis.lana.merten.dev/issues/35), [#38](https://taxis.lana.merten.dev/issues/38), [#39](https://taxis.lana.merten.dev/issues/39), [#40](https://taxis.lana.merten.dev/issues/40), [#41](https://taxis.lana.merten.dev/issues/41), [#42](https://taxis.lana.merten.dev/issues/42), [#43](https://taxis.lana.merten.dev/issues/43), [#44](https://taxis.lana.merten.dev/issues/44), [#45](https://taxis.lana.merten.dev/issues/45); interface-discharge issues: [#276](https://taxis.lana.merten.dev/issues/276) (anabelian interface), [#277](https://taxis.lana.merten.dev/issues/277) (mod-ℓ torsion and representation), [#278](https://taxis.lana.merten.dev/issues/278) (container/log-volume/hull instantiation), [#279](https://taxis.lana.merten.dev/issues/279) (étale theta, anabelian side)

## License

License: Apache 2.0 (see [LICENSE](LICENSE)).

---

## 日本語

[English](#iut-proof-explorer) · [日本語ガイド](docs/ja.md) · [研究記録](RESEARCH.md) · [未解決問題](OPEN_PROBLEMS.md) · [リリースノート](RELEASE_NOTES.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)

IUT Proof Explorer は、宇宙際タイヒミュラー理論（IUT）の一部を Lean 4 で調べる独立した研究プロジェクトです。[LANA の形式化](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a)を土台に、対数体積の二つの評価の差が、許す自己同型の範囲によってどう変わるかを調べています。

**ベータ版のソーススナップショット · 2026-12-12。** Lean のソースと依存関係のピンは `v0.1.0-beta` に一致します。Lean と Mathlib は `v4.32.0` に固定しています。[検証の範囲](RELEASE_NOTES.md#known-limitations)を確認してください。

> **読み方.** このリポジトリは IUT 全体を検証していません。`Cor312VariantHolds`、一般の `Wall` と `Wall.SSIneq`、ABC 予想は未証明です。`gap_pos` と `gapOpenStable_eq_zero` は、許す自己同型の族が異なります。問題8(c)の手順4は未解決です。`Iut.classicalABC_of_variant` と `Iut.abc_of_cor312Variant` は条件付きの含意です。記録されている公理は `propext`、`Classical.choice`、`Quot.sound` だけです。

図は、すでに記録されている主張を見るためのものです。新しい定理は加えていません。英語の詳しい技術文書は [このファイルの英語部分](#iut-proof-explorer) です。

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

`gap_pos` は、広い族 `tensorAut` のもとで、この形式化の任意の初期 Θ データ `D` について差が正であるという定理です（`Iut/WallEquiv/Ind2Orbit.lean`）。`gapOpenStable_eq_zero` は、対数殻の開部分格子を保つ `OpenStable` 族について、その族で計算した差がゼロであるという定理です（`Iut/WallEquiv/Ind2Fidelity.lean`）。計算に使う族が異なるので、二つの結論は両立します。問題8(c)の手順1から3は、`K` が `ℚ_p` の有限拡大である場合に証明しています。手順4の `IsmFactorStatement` と、差がゼロである目標 `GapIsmStatement` は [`Iut/WallEquiv/IsmStatements.lean`](Iut/WallEquiv/IsmStatements.lean) で命題を定義した段階であり、未証明です。したがって `gapOpenStable_eq_zero` は (Ind2) の像にはまだ適用できません。`Iut.classicalABC_of_variant` が確かめているのは `Cor312VariantHolds → ClassicalABC` だけです。`Iut.abc_of_cor312Variant` が確かめているのは `Cor312VariantHolds → ABC` だけです。`Thm311Package`、`MultiContainer`、`EtaAlg`、`LogThetaLattice` についての結果は、それらの形式モデルに関するものです。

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

Git、[elan](https://github.com/leanprover/elan)、Python 3、curl、tar、zstd を用意します。初回はダウンロード約 2 GB、空き容量 12 GiB（Lean 未導入なら 16 GiB）が目安です。Apple silicon ではネイティブの arm64 シェルを使います。すでに最新のチェックアウトは取得を省き、その後も `lake build --no-build` と公理の確認を行います。`lake exe cache get` が Mathlib キャッシュを導入します。`lake_cache_fetch.py` は SHA-256 を照合し、公開リリース `lake-cache` から LANA の依存関係と `Iut` のコンパイル済み出力を展開します。取得に失敗すると setup は終了します。このチェックアウト用のコンパイル済み出力がない場合、または `lake build --no-build` が古い目標を見つけた場合、`IUT_SETUP_BUILD=0` はビルドせずに停止します。この変数を外すと、数時間かかりうるソースからのビルドを許します。成功すると `PASS` が表示されます。`.lake/setup/record.md` には `gap_pos` と `gapOpenStable_eq_zero` があり、それぞれ `[propext, Classical.choice, Quot.sound]` となることを確認します。復元した `.olean` をカーネルは再検査しません。Lean 4.32.2 で入ったカーネルの修正は、このベータ版の検証記録の外です（`RELEASE_NOTES.md`）。[小さな動作例とソースからの検証手順](#run-a-small-example-or-contribute-a-lemma)もあります。

配布用の Git bundle から始める場合は、先に `git clone iut-proof-explorer-2026-12-12.bundle iut-proof-explorer` を実行し、`cd iut-proof-explorer` で移動してください。

### 何が分かったか

この形式化の任意の初期 Θ データ `D` について、次の二つを Lean で証明しています。

| 許す自己同型 | 結論 | 証明 |
| --- | --- | --- |
| 上流のモデルが採用した広い族 `tensorAut` | 差は正 | [`gap_pos`](Iut/WallEquiv/Ind2Orbit.lean#L1624-L1628) |
| 各因子の対数殻の開部分格子をすべて保つ族 | この族で計算した差はゼロ | [`gapOpenStable_eq_zero`](Iut/WallEquiv/Ind2Fidelity.lean#L299-L301) |

計算に使う族が異なるので、二つの結論は両立します。[局所項の計算と出典](https://github.com/lana-agents/iut/issues/2)も参照してください。

**残る問題** は、原論文の `Ism` の作用を、このモデルの各因子でどう表すかです。[問題8(c)](OPEN_PROBLEMS.md#p8)の手順3までに、有限拡大体上での `ℚ_p` 線形性を示しました。手順4の `IsmFactorStatement` と、そこから期待される `GapIsmStatement` は、[命題を定義した段階](Iut/WallEquiv/IsmStatements.lean)です。[別の研究で固定座標を使った結果との比較](prior-art/reviews.md#p8-fixed-ism)を整理しています。

**ABC 予想について**、上流から継承した[定理](Comparator/Solution.lean) `Iut.abc_of_cor312Variant` は `Iut.Cor312VariantHolds → _root_.ABC` という条件付きの含意です。[`Iut.classicalABC_of_variant`](Iut/MainTheorem.lean) は `Cor312VariantHolds → ClassicalABC` だけを確かめます。[系3.12の変種](Iut/Cor312/Statement.lean)は仮定です。このリポジトリではその仮定、一般の `Wall`・`Wall.SSIneq`、ABC 予想は未証明です。IUT 全体の検証も完了していません。`Thm311Package`、`MultiContainer`、`EtaAlg`、`LogThetaLattice` についての結果は、それらの形式モデルに関するものであり、すべての本物の初期 Θ データについての主張ではありません。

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

- **文献を照合する。** [開部分格子での安定性](Iut/WallEquiv/Ind2Fidelity.lean#L118-L125)を [IUT II, Example 1.8(iv)](https://ems.press/journals/prims/articles/201526) および [Minamide–Tsujimura, Theorem 7.4](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1973.pdf#page=59) と比べられます。箇所と足りない仮定を添えて、[出典や説明の修正](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=3-correction.yml)を提案できます。
- **再現結果を共有する。** [再現報告](https://github.com/hirorylabo/iut-proof-explorer/issues/new?template=4-report.yml)に実行記録を添えます。失敗時のログに個人情報が含まれていないか確認してください。
- **補題や反例に取り組む。** [先行研究](PRIOR_ART.md)と[過去の試行](attempts/README.md)を確認し、[対象を一つ予約](CONTRIBUTING.md#claim-a-target)します。予約は最後の進捗報告から72時間有効です。AI エージェントを使う場合も同じ検証を行います。[エージェント向けの手順](AGENTS.md)

[Apache-2.0](LICENSE) · [著作権と変更点](NOTICE) · [引用情報](CITATION.cff) · [原論文へのリンク](references/README.md) · [ABC Proof Navigator](https://github.com/hirorylabo/abc-proof-navigator)
