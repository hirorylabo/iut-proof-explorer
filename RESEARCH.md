# IUT Proof Explorer Research Log (`RESEARCH.md`)

This document records the chronological research history, cross-repository deduplication survey, proved theorems, falsified hypotheses, unresolved barriers, and audit logs of **IUT Proof Explorer** so any mathematician, Lean developer, or AI agent can independently reproduce, audit, and resume the work without repeating prior surveys or dead ends.

> **Reading the history.** Development notes use the original branch names, issue numbers and commit IDs. [History map](docs/history-map.tsv) pairs the original IDs with the identifiers from the December 8 staging history. Later records identify their revision explicitly. The standalone Git bundle contains a baseline without the paper and a second commit with the fork’s changes. Those historical commits and private issue numbers are archival references, not links into a fresh clone. New work targets `main`.

---

## 1. Repository Baseline & Provenance

- **Project**: IUT Proof Explorer, a research fork of [`lana-agents/iut`](https://github.com/lana-agents/iut)
- **Historical research branch**: `cursor/iut-unexplored-paths-1a7c`
- **Upstream Source**: `https://github.com/lana-agents/iut` (`Apache-2.0`)
- **Upstream `main` Base SHA**: `b4a9966ffe09b5019b57e05b2497972b22799e4a` (2026-11-22, `MR18 T10 run 17: Tate characters and tempered Frobenioid data on the genuine Π_v at V^bad`)
- **Initial Local Merge / Checkpoint SHAs**:
  - `13554af405dd123164359fe43ae2efb7f3427e56` (`Initialize project`)
  - `0226c621994017208258bb6c9b50cebb505b7182` (`Merge branch 'main' of /tmp/iut-upstream`)
  - `2b7eae675ee6532523aa44028a1fbbf2c55d0246` (Initial `RESEARCH.md` checkpoint)
  - `b83443d7e5bc90750c9065ad75d63569f91f23ef` (`Iut/WallEquiv/Unexplored.lean` checkpoint)
- **Toolchain & Pinned Dependencies (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`)**:
  - `leanprover/lean4:v4.32.0`, Mathlib `v4.32.0`, and all 15 upstream pinned repositories (`tate-curves-theta`, `padic-log-volume`, `genl`, `heights`, `pi1`, `orbicurve-cores`, `belyi`, `oka`, `tempered-fundamental-groups`, `local-class-field-theory`, `weil-curves`, `continuous-kummer-theory`, `formal-schemes`, `elliptic-curves`, `curves-jacobian`).
- **License**: Apache License 2.0 (`LICENSE`); all upstream copyright headers and attributions preserved.

<a id="source-headers-of-the-six-added-modules"></a>

### Source headers of the added modules

These eleven files are absent from the upstream baseline `b4a9966`. The introducing commits below establish when each file entered this branch. The commits of the first six already contain the header `Authors: LANA Project`. Commit `153de32` (PR #3) replaced the `Copyright` and `Authors` lines of those six files with `Luna@os0x.com`, following the rule in [`PRIOR_ART.md`](PRIOR_ART.md) §2 that files new to this fork carry the contributor's own copyright line; no other line of these files changed. `IsmNorm.lean` and `IsmLog.lean` (PR #15) carry the `Luna@os0x.com` lines from their introducing commits. So do `PadicSmul.lean`, `IsmStatements.lean` and `IsmLinear.lean` (PR #20). On 2026-12-05 the repository owner confirmed that `Luna@os0x.com` is their own name. If a file reuses earlier work without credit, a correction can identify the file, the original work and the appropriate credit. [Report an attribution correction](https://github.com/hirorylabo/iut-proof-explorer/issues/new)

| Module under `Iut/WallEquiv/` | Introducing commit |
|---|---|
| `Unexplored.lean` | `b83443d` |
| `Ind2Orbit.lean` | `a3df8ab` |
| `Ind2Tiers.lean` | `2c2243b` |
| `ContainerAndWall.lean` | `e2e9940` |
| `Synthesis.lean` | `fad25d5` |
| `Ind2Fidelity.lean` | `aca2eb7` |
| `IsmNorm.lean` | `7ea89dc` |
| `IsmLog.lean` | `41c7179` |
| `PadicSmul.lean` | `1555692` |
| `IsmStatements.lean` | `1555692` |
| `IsmLinear.lean` | `1555692` |

---

## 2. Honesty Boundaries

1. **Conditional ABC vs. proving IUT/Wall**: `Comparator/Challenge.lean` and `Comparator/Solution.lean` (`Iut.abc_of_cor312Variant : Iut.Cor312VariantHolds → ABC`) verify only that `Cor312VariantHolds` implies `formal-conjectures`' `ABC.abc`. None of the results in this repository prove `Cor312VariantHolds`, `Wall`, `SSIneq`, or the ABC conjecture.
2. **Model vs. genuine `InitialThetaData`**: Theorems on `Thm311Package`, `MultiContainer`, and `EtaAlg` establish structural properties or counterexamples inside those formal abstractions. Theorems quantified over `D : InitialThetaData.{0}` (e.g., `gap_pos`, `gap_le_sum_log_add`, `logVol_hull_vcI_ge`) hold unconditionally for every genuine `InitialThetaData` in the repository's formalization.
3. **Positivity `gap D > 0` caveat**: `WallEquiv.gap_pos` is a statement about the (Ind2)-indeterminacy used by `Iut/WallEquiv/Gap.lean`, namely `tensorAut` (`∏_j Aut_{ℤ_p}(𝓘_{c j})`), which `Iut/Concrete/LocalConstruct/IndAut.lean` explicitly documents as a deliberate enlargement of IUT III's `Ism`. Under `fieldAut`, `unitScalarAut` (`Ism` scalars), or their composite `fieldUnitAut`, the gap vanishes identically (`Ind2Tiers.gapField_eq_zero`, `gapUnitScalar_eq_zero`, `gapFieldUnit_eq_zero`). `tensorAut` is larger than (Ind2) alone: `Ism(G_K) = ℤ_p^×` (Minamide–Tsujimura), and the tier of automorphisms stabilizing every open `ℤ_p`-submodule of the log-shell has gap `0` (`Ind2Fidelity.gapOpenStable_eq_zero`). This does **not** make `gap_pos` a model artifact: (Ind1) contains maps `α_+` induced by non-geometric automorphisms of `G_v`, which lie in `tensorAut`, and Urahigashi (Zenodo 24572663, Thm 7.1, unverified here) states that at small places they reach the same hull as `tensorAut`. See Phase 5.

---

## 3. Deduplication survey at the recorded revisions (2026-12-02)

> The original external survey covered 30 repositories on 2026-12-02. The current [topic index](PRIOR_ART.md), [registry](prior-art/registry.tsv) and [review decisions](prior-art/reviews.md) supersede the dated rows about other repositories below. On 2026-12-05, the local Lean check at dependency revision `a6655a871f92138e486362f08f7df48204f3e985` confirmed the type and axiom report of `PadicField.existence` for the norm-group step in P8(c). The review records its hypotheses, output and remaining comparison. Re-check sources with `./scripts/prior_art_check.sh --topic P8 --review` using your problem number.

To avoid re-implementing existing work, all upstream branches, public forks, grandchild forks, issues, PRs, and related public repositories were inspected against `b4a9966ffe09b5019b57e05b2497972b22799e4a`:

| Source | Revision / Scope Checked | Findings vs. `b4a9966` | Overlap / Novelty Impact |
|---|---|---|---|
| `lana-agents/iut` `main` | `b4a9966ffe09b5019b57e05b2497972b22799e4a` | Latest upstream commit (2026-11-22); zero commits since `2b7eae6`. | Base reference. Active upstream work is MR0–MR30 (`Iut/Multiradial/ROADMAP.md`), `shell_lint`, `Tripod` at `p = 2`, and `[FrdI]` Thm 6.4 wiring. |
| `lana-agents/iut` all 52 branches | `git ls-remote` + `rev-list` across all branches | 49 branches have 0 unmerged commits vs `b4a9966` (all `wp-wall*`, `wp-gap`, `wp-hull-switch`, `wp-nonderiv`, `wp-vci-check` are merged). Remaining 3 (`gh-pages`, `wp-lgp` `a49eb68`, `wp-reconstruct` `f685f6a`) are Oct 2026 snapshots superseded on `main`. | No hidden unmerged `Wall`/`WallEquiv` work on upstream branches. |
| `tdupu/iut` (only GitHub fork; 0 grandchild forks) | `main` (`553076af`) + all 20 `wp-*` branches | `main` is 0 ahead / 43 behind `lana-agents/iut:main`; all `wp-*` branches are 0 ahead of `b4a9966` (`gh-pages` only ahead=2). | Zero unique commits or Lean diffs. |
| `lana-agents/iut` PRs & Issues (#1–#4) | Issues #1, #2, #3 (withdrawn), #4; 0 PRs | **Issue #1** (`jacobalansussman`, gist `SzpiroFromVariant.lean`): `Cor312VariantHolds` has no upper bound on `ℓ` and forces Szpiro bounds for `ℓ ≈ 3 log N`. **Issue #2 & #4** (`turahigashi`, Zenodo 23954194 / 24039377 / 24043000 / 24213391): links paper-only notes on `ind2Term` (`(ord_p θ − κ_v(θ)) log p`), `Ism` unit scalars, and Step (xi) questions. | Issue #2 explicitly states its `ind2Term` closed form and `Δ(D) > 0` proof are **on paper with no Lean code** on top of `lana-agents/iut`. |
| `turahigashi/iut-explicit-initial-theta` | `main` (`a1d1b6c`, 2026-11-26) | Superseded by [`PRIOR_ART.md`](PRIOR_ART.md) §3. `ind2-gap/` contains LaTeX and Python verification scripts (no Lean); `three-tiers/` is a paper. `log-shell-edge/` is a paper with Lean `v4.30.0` checks that take the cited results as hypotheses, on its own definitions rather than `Gap.lean`/`InitialThetaData`. | The fork supplies Lean proofs on the upstream `InitialThetaData`, `leastHull`, and gap definitions. Urahigashi gave the paper formula and clarified its scope. This comparison concerns the listed revisions. [Upstream discussion](https://github.com/lana-agents/iut/issues/2) · [Paper v1.1.0](https://doi.org/10.5281/zenodo.24039377) |
| Other GitHub repos (`Takkun-kohinata/IUT_LEAN`, `com-junkawasaki/iut-lean`, `Krakaur/iut-lean-reference`, `Gogopex/iut-lean`, `thelegend237/IUT-Lean`) | GitHub repo search | Independent prototypes / finite-symmetry toy models; not forks of `lana-agents/iut`. | No overlap with `Wall`/`WallEquiv`/`InitialThetaData` among these five. Later repositories that do overlap (`tommac/cor312-obstruction-lean`, `adamrsophie/IUTLean`, `yygotm/expest-section5-lean`) are tracked in [`PRIOR_ART.md`](PRIOR_ART.md). |

---

## 4. Research Phases & Lean-Verified Results

All new Lean modules live in `Iut/WallEquiv/` and are imported in `Iut.lean`:

### Phase 0 — Initial Gap & Drift Probes (`Iut/WallEquiv/Unexplored.lean`, SHA `b83443d`)
- **`ScalarScale` & central scalars**: `scalarScale_of_not_bad`, `indAut_image_smul_algebraMap`, `thetaFinite_eq_smul_shell_of_scalarScale`, `ind2Term_eq_zero_of_scalarScale`, `ss_iff_variant_of_scalarScale`.
- **Exact gap equivalence**: `gap_eq_zero_iff_ind2Term` (converse to `gap_eq_zero_of_ind2Term`: `Δ(D) = 0 ↔ ∀ i p c, ind2Term D i p c = 0`).
- **Literal `(Ind1)`-union bound**: `ind2TermLit`, `ind2TermLit_nonneg`, `ind2Term_le_ind2TermLit`, `ind2Term_eq_zero_of_ind2TermLit`. Proves passing to the literal union `litLabels` never shrinks `ind2Term`.
- **One-sided drift separation**: `Thm311Package.Var`, `Thm311Package.RowWall`, `rowWall_drift_iff_nonneg` (`RowWall (s - 1) ↔ 0 ≤ V`), `rowWall_symm_imp_ss`, `exists_package_rowWall_not_var` (`ℓ = 7, V = 0, R = -s·a` satisfies `RowWall (s - 1)` and `0 ≤ V` while failing both `Var` and `SS`).

### Phase 1 — Track 1: Exact `(Ind2)` Orbit Hull, Closed Form, Positivity & Bounds (`Iut/WallEquiv/Ind2Orbit.lean`)
Formalized over `Iut.LocalConstruct` and `Iut.WallEquiv` for **every prime `p`** (tame or wild, odd or `p = 2`) without tameness assumptions in the core lattice theorem:
- **Lattice structure of `factorLogShell`**: `isOpen_logShell_completion`, `isClosed_logShell_completion`, `isCompact_logShell_completion`, `padicEmb_mul_mem_logShell`, `factorLogShellSubmodule` (`Module.Finite`, `Module.Free`, rank `[K_v : ℚ_p]` via `finrank_factorLogShellSubmodule`), and `exists_lattice_bases` / `mem_span_orbit_of_not_mem_smul` (transvection generation on `Λ \ pΛ`).
- **Scaling exponent `logShellExp w y`** (`= max { k ∈ ℤ | y · 𝓘_w ⊆ p^k · 𝓘_w }`): `logShellExp_mem`, `succ_logShellExp_not_mem`, Mochizuki-constant sandwich `logShellExp_gt` / `logShellExp_le`, tame specialization `logShellExp_eq_floor_of_tame` (`κ = ⌊ord_p y⌋`), and exact equality criterion `ordp_eq_logShellExp_iff` (`ord_p y = κ ↔ y · 𝓘_w = p^κ · 𝓘_w`).
- **Exact Orbit Hull Theorem (`LocalConstruct.leastHull_orbitUnion_incl`)**:
  `leastHull (.finite p) c (orbitUnion p c (incl p c l w h y)) = p^(logShellExp w y) • leastHull (.finite p) c (tensorLogShell p c)`.
- **Closed form & vanishing (`WallEquiv`)**:
  - `ind2Term_eq`: `ind2Term D i p c = (ord_p(q_v^{j²}) - ind2Exp D i p c) * log p`.
  - `ind2Term_eq_zero_iff` & `ind2Term_eq_zero_iff_smul_logShell_eq`.
  - `ind2Term_eq_fract_of_tame` (`Int.fract(ord_p(q^{j²})) * log p`) and `ind2Term_lt_log_of_tame`.
  - `ind2Term_eq_zero_of_unramified`: vanishes whenever `p` is odd and `ramIdx D.Kt (ind2Place D i p c) = 1` (even over `p ∈ D.badChars` at good places of mixed-profile primes, and even when `q^{j²} ∉ ℚ_p`).
  - `ind2Term_two_unramified`: at `p = 2` unramified, `ind2Term ∈ {0, log 2, 2 log 2}` (log-shell is not an `𝓞_w`-module when `K_w ≠ ℚ_2`).
- **Genuine `InitialThetaData` non-vanishing & uniform upper bounds**:
  - `not_exists_int_ordp_qroot_pow`, `not_exists_int_ordp_ind2Elt`, `ell_dvd_ramIdx_of_bad` (`D.ℓ ∣ ramIdx D.Kt v` at every bad place `v`), `ramIdx_ne_one_of_bad`.
  - `ind2Term_pos_of_isBadK`, `ind2Term_ge_of_isBadK` (`≥ log p / (2ℓ[F : ℚ])`), **`gap_pos_of_mem_VBad`**, and **`gap_pos`** (`0 < gap D` for **every genuine `InitialThetaData.{0}`**).
  - `gap_le_sum_log_add` (`Δ(D) ≤ ∑_{q ∈ badChars} (log q + 3 + log [K : ℚ])`) and `gap_le_sum_log_of_tame` (`≤ ∑_{q ∈ badChars} log q`), independent of `ord_w(q_w)`.

### Phase 2 — Track 2: Indeterminacy Group Tiers & Generalized `ScalarScale` (`Iut/WallEquiv/Ind2Tiers.lean`)
- **Falsified linear chain, proved diamond (`tier_chain`)**:
  - Disproved `unitScalarAut ⊆ fieldAut`: `not_unitScalarAut_subset_fieldAut` (`-1 ∈ unitScalarAut \ fieldAut`), `not_fieldAut_subset_unitScalarAut`, `eq_id_of_mem_unitScalarAut_of_mem_fieldAut`.
  - Proved the exact diamond: `unitScalarAut ∪ fieldAut ⊆ fieldUnitAut ⊆ tensorAut ⊆ latticeAut`.
- **Small tiers vanish identically**:
  - Proved `norm_algEquiv_completion_eq` (`‖τ x‖ = ‖x‖` for every `τ : completionAt K w ≃ₐ[ℚ_[p]] completionAt K w`, all primes/ramifications, by bicontinuity + finite group order).
  - Proved `ind2TermWith_unitScalarAut_eq_zero`, `ind2TermWith_fieldAut_eq_zero`, `ind2TermWith_fieldUnitAut_eq_zero`, `gapField_eq_zero`, `gapUnitScalar_eq_zero`, `gapFieldUnit_eq_zero`.
  - Proved `gap_eq_zero_iff_images` and `exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero` (isolating `tensorAut \ fieldUnitAut` as the exact source of `Δ(D) > 0`).
- **Generalized `ScalarScale` & `Unexplored` bridge**:
  - `leastHull_thetaWith_eq_of_sandwich`, `smul_tensorLogShell_eq_of_subset` (via Haar measure), `ind2Term_eq_zero_of_scaleElt_eq_mul` (`scaleElt = algebraMap t * u` with integral unit `u` stabilizing `⊗𝓘`), `ind2Term_eq_zero_of_odd_unramified` (note: by `ell_dvd_ramIdx_of_bad`, `hunr` across *all* places over `p` forces `p ∉ D.badChars` for genuine `D`; use `WallEquiv.ind2Term_eq_zero_of_unramified` (`Ind2Orbit.lean`) for good places over mixed-profile bad primes).
  - **`scalarScale_of_qroot`**: proved the `sectPlace → finPart` transport left open in `Unexplored.lean`.

### Phase 3 — Track 3: Global Container Lower Bound, Bounded Non-Derivability & Non-`ThetaShift` Walls (`Iut/WallEquiv/ContainerAndWall.lean`)
- **Unconditional global container lower bound (discharging the gap noted in `NonDerivable.lean` & `VcI.md`)**:
  - `LocalTheory.smul_integral_subset_leastHull` and `componentVol_leastHull_nonneg_of_one_mem` (`1 ∈ U` implies `0 ≤ μ^log(hull U)`).
  - `componentVol_leastHull_tensorLogShell_nonneg` (all primes, tame or wild) and `card_mul_log_pi_le_componentVol_leastHull_archLogShell` (`|I|·log π ≤ μ^log(hull 𝓘_∞)` via `π^{|I|}·1 ∈ archLogShell`).
  - **`ContainerAndWall.logVol_hull_vcI_ge`**: `((nC D + 3) / 2) * log π ≤ logVol D (hullOf D (vcI D))`, hence `logVol_hull_vcI_nonneg` and `logVol_hull_vcI_pos` for **every genuine `InitialThetaData D`**.
- **Bounded Non-Derivability (`HasEstimate` / `IsBoundedPackage`)**:
  - Encoded `0 ≤ V` + IUT IV-style `R ≤ C - s' * a` (`0 < s' < s`) as a `Prop`-valued predicate `HasEstimate P C s'` (introducing zero `Prop`-field structures).
  - `bounded_nonDerivability`: `Xi` (`⇔ SS`) and `Var` (`-a ≤ R`) remain independent even under `IsBoundedPackage`; `xi_forced_iff_linear` / `var_forced_iff_linear` prove that a linear coupling `κ·a ≤ V` forces them iff `κ ≥ s - 1`.
  - `hasEstimate_ofThetaData`: connects genuine `InitialThetaData` (filling `0 ≤ V` via `logVol_hull_vcI_nonneg`).
- **Non-`ThetaShift` `Wall` separation (`Wall.shiftAlg`)**:
  - `wall_shiftAlg_iff`: `Wall D (shiftAlg D κ hκ) ↔ -|log q| ≤ κ + logVol(hull(VC(I)))`, interpolating from `SSIneq` (`κ = -s·|log q|`) to `Corollary312Variant` (`κ = shiftMax D = R - V`).
  - `exists_lgpLaw_wall_iff_variant` & `exists_wall_not_thetaShift`: `LGPLaw + SHESides + Multiradial + IPL + Wall` characterizes `Corollary312Variant`, and `ThetaShift` is the exact dividing assumption that forces `SSIneq`.

### Phase 4 — Consequences of `gap_pos` Across the Modules (`Iut/WallEquiv/Synthesis.lean`)
Namespace `Iut.WallEquiv.Synthesis`; every statement is quantified over a genuine `D : InitialThetaData.{0}`:
- **Vacuous hypotheses**: `not_forall_ind2Term_eq_zero_of_bad` and `not_forall_scalarScale_of_bad` show that the hypotheses of `ss_iff_variant_of_ind2Term` (`Gap.lean`) and `ss_iff_variant_of_scalarScale` (`Unexplored.lean`) never hold; pointwise, `not_scalarScale_of_isBadK`. The central-scalar route of Phase 0 cannot close the gap.
- **(SS) forces (Var) strictly**: `ss_imp_variant_lt` (`SSIneq D → −|log q| < −|log Θ|`).
- **Strict tier separation**: `gapField_lt_gap`, `gapFieldUnit_lt_gap`, and `exists_tensorAut_not_fieldUnitAut` (the hypothesis `gap D ≠ 0` of `Ind2Tiers.exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero` discharged).
- **Nondegenerate `shiftAlg` interpolation**: `shiftMax_eq_gap_sub` (`κ_max = Δ(D) − s·|log q|`), `neg_s_mul_a_lt_shiftMax`, `not_thetaShift_shiftAlg_shiftMax`, and `exists_lgpLaw_wall_not_thetaShift_iff_variant` (`exists_wall_not_thetaShift` without its `¬ SSIneq D` hypothesis, as an equivalence with `Corollary312Variant`). Every `shiftAlg` is a set-theoretic transport, so it violates (C9) APT (`shiftAlg_setTransport`, `not_apt_shiftAlg`).
- **Container bound on the window**: `gap_add_logVol_hull_vcI`, `gap_lt_rhs_add` (`0 < Δ(D) < −|log Θ| + s·|log q|`, using `ContainerAndWall.logVol_hull_vcI_pos`), and the conjunction `summary`.

### Phase 5 — Fidelity of `tensorAut` to (Ind1), (Ind2) (`Iut/WallEquiv/Ind2Fidelity.lean`)
Question: is the positive gap of `gap_pos` a property of IUT III's indeterminacies, or of the model's enlargement `tensorAut`?
- **Sources read**: [IUTchII], Example 1.8 (iv) (`Ism(G)`; upstream `Multiradial.PrimeStrip.Ism`); [IUTchIII], Theorem 3.11 (Ind1), (Ind2); [IUTchIV], Proposition 1.2 and the proof of Theorem 1.10, Step (v) (an arbitrary `φ`, `latticeAut` here, absorbs (Ind1) and (Ind2) for an upper bound); Urahigashi, *How far automorphisms of a p-adic absolute Galois group move the ring of integers* v1.2.0 (Zenodo 10.5281/zenodo.24572663), Section 7 and the related-work section, which cites Minamide–Tsujimura (RIMS-1973, Thm F): `Ism(G_K) = ℤ_p^×`.
- **(Ind2) alone gives no gap.** With `Ism(G_K) = ℤ_p^×` the (Ind2) tier is `unitScalarAut`, already of gap `0` (`gapUnitScalar_eq_zero`). Independently of that theorem, an element of `Ism(G_k)` commutes with norm maps and so stabilizes every norm subgroup of `O_k^{×μ}`, i.e. (local existence theorem) every open `ℤ_p`-submodule of `𝓘_v`; this step is a paper argument, not formalized. Formalized (standard axioms only): `exists_eq_smul_of_forall_pow_smul_le` (Krull + `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`), `exists_eq_smul_of_openStable`, `openStableAut` with `unitScalarAut_subset_openStableAut`, `openStableAut_subset_tensorAut`, `exists_eq_smul_of_mem_openStableAut`, and `ind2TermWith_openStableAut_eq_zero`, **`gapOpenStable_eq_zero`**, `gapOpenStable_lt_gap`, `exists_tensorAut_not_openStableAut`. Adding field automorphisms keeps the gap `0` (`gapFieldUnit_eq_zero`).
- **(Ind1) can restore it.** (Ind1) contains automorphisms of `G_v` that are not field automorphisms; through the mono-anabelian reconstruction they induce `ℚ_p`-linear maps `α_+` that preserve the log-shell (so they lie in `factorAut`) but not `O_K`. Urahigashi, Theorem 7.1 (paper; its Lean checks take the cited results as hypotheses; not checked here) states that at small places (`p` odd, `e ≤ p − 2`) the actual class `⊗_i c_i·α_{i,+}` reaches the hull `p^{⌈λ⌉−d_I}·(R_I)^∼`, the same as the factorwise lattice automorphisms. All six bad places of the paper's explicit datum `D109` are small.
- **Verdict**: `tensorAut` is not (Ind2), but it is not shown to overstate (Ind1)+(Ind2) either. Granting Urahigashi's Theorem 7.1, at small places the gap of `tensorAut` is the gap of the actual indeterminacies, so `gap_pos` reflects IUT's (Ind1) rather than a modelling artifact; Mochizuki's own report mentions "a small discrepancy (arising from (Ind1,2,3) + hull)" [Fm26, p. 11, as quoted by Urahigashi]. At wild places and at `p = 2` nothing is known. None of this bears on `Wall`, `SSIneq`, `Cor312VariantHolds` or ABC.
- **Verification (2026-12-02, this session)**: `lake env lean Iut/WallEquiv/Ind2Fidelity.lean` exit `0`; `lake build Iut.WallEquiv.Ind2Fidelity --wfail` succeeded; `#print axioms` on all 14 declarations of `Iut.WallEquiv.Ind2Fidelity` gives exactly `[propext, Classical.choice, Quot.sound]`; `./scripts/audit_trust.sh`, `git diff --check` and `lake exe mk_all --lib Iut --git --check` (header stripped) passed. The full `.orchestra/validation.sh` (whole-library `lake build --wfail`, `shell_lint.sh --ratchet`, `audit_axioms.sh`) was **not** run.
- **Novelty**: the statement `Ism(G_K) = ℤ_p^×` is Minamide–Tsujimura's; the (Ind1) analysis is Urahigashi's. New here is only the Lean reduction "open-stable ⇒ `ℤ_p`-scalar ⇒ gap `0`" on the genuine `InitialThetaData` model. Whether Urahigashi's repository (`turahigashi/iut-explicit-initial-theta`, Lean 4.30) already formalizes an equivalent statement was not checked (GitHub code search returned nothing).

### Phase 6 — `Ism(G_K)` preserves the subgroups of finite index of `O_K^{×μ}` (`Iut/WallEquiv/IsmNorm.lean`)

Problem 8 (c), first half: the class-field-theoretic step that Phase 5 records as a paper argument, checked on the upstream definitions of `Ism` and `latticeH`. Lean sources at `7ea89dcf038717e7ee2b7a69c6993e8aa24b193e`.

- **Statement** (`IsmNorm.map_eq_of_relIndex_ne_zero`): for `K : IntermediateField ℚ_[p] (PadicAlgCl p)` with `[FiniteDimensional ℚ_[p] K]`, `ι ∈ Multiradial.PrimeStrip.Ism p K` and a subgroup `V ≤ latticeH p K ⊤` with `V.relIndex (latticeH p K ⊤) ≠ 0`, `V.map ι.toMonoidHom = V`. `IsmNorm.IsmV.map_eq_of_relIndex_ne_zero` states it for `IsmV D v` and `L_v = ι(K_v)`, for every `v ∈ V^non` of every `D : InitialThetaData.{0}`. No hypothesis beyond those in the signatures.
- **Proof route**: `latticeH p K ⊤` and `latticeH p K G_L` are the images of the units of norm one of `K` and of `L` (`latticeH_top_eq_range`, `latticeH_fixingSubgroup_eq_range`, from `InfiniteGalois.fixedField_fixingSubgroup`). `normQ L`, the product over lifts in `G_K` of the `K`-embeddings of `L`, commutes with `G_K`-equivariant maps (`map_normQ`) and is the field norm on units of norm one (`normQ_toOxMu`, from `Algebra.norm_eq_prod_embeddings`). With `V'` the preimage of `V` in `O_K^×` and `m` its index, `V' ⊔ (Kˣ)^m` has finite index (`index_sup_powRange_ne_zero`, via `PadicField.exists_abFin_normGroup_le_pow'`) and is a norm group `N_{L/K} Lˣ` by `PadicField.existence` (pinned `lana-agents/local-class-field-theory` `a6655a8`); its units of norm one lie in `V'` (`mem_of_mem_sup_powRange`) and are norms of units of norm one (`exists_normUnits_eq`, from `‖N_{L/K} y‖ = ‖y‖^{[L:K]}`). `G_L` is open (`IntermediateField.fixingSubgroup_isOpen`), so `ι` preserves `latticeH p K G_L` and hence `V`.
- **Labels**: `Ism`, `latticeH` and the model `O^{×μ}(G) = O^{×μ}_{\bar{ℚ}_p}` with `G_K = Gal(\bar{ℚ}_p / K)` are upstream's (`Iut/Multiradial/PrimeStrip/Kummer.lean`, `Mu.lean`). Following [IUTchII] Example 1.8 (iv) as quoted there, the conditions on `Ism` (`G_K`-equivariance, preservation of the lattice of each open `H`) are the paper's; the continuity of the paper's isometries is not imposed (model choice), so the statement holds a fortiori for the paper's `Ism(G)`. "Finite index" is the relative index in `latticeH p K ⊤`.
- **Verification (2026-12-05, this session)**: `lake env lean Iut/WallEquiv/IsmNorm.lean` exit `0` with no warnings; `#print axioms` on all 28 declarations of `Iut.WallEquiv.IsmNorm` gives exactly `[propext, Classical.choice, Quot.sound]`; `lake exe mk_all --lib Iut --git --check` (header stripped) passed. The full gate run is recorded in the pull request that adds this module.
- **Not done (second half of Problem 8 (c))**: transport along `log` to `Ind2Fidelity.OpenStable` on `LocalConstruct.Factor`. Upstream `Iut/Reconstruction/Local/LogShellGalois.lean` already provides `logΩ` with torsion kernel (`logΩ_eq_zero_iff`), `logEquivMu : k∼ ≃+ Ω`, a second definition `Reconstruction.Ism p Ω k` (lattices of finite subextensions instead of open subgroups, also without continuity) and `ismLogEquiv_logShell` (`Ism` preserves each log-shell `𝓘_E`). Remaining: (1) identify `Multiradial.PrimeStrip.Ism p K` with `Reconstruction.Ism p (PadicAlgCl p) K` (`OxMuBar p` against `unitsMu`, `‖·‖` against `nrm`); (2) turn `map_eq_of_relIndex_ne_zero` into stability of every open `ℤ_p`-submodule of `𝓘_K` under `ismLogEquiv`; (3) the `ℚ_p`-linearity of `ismLogEquiv` on `K`; (4) compare `L_v = ι(K_v)` with `Factor` (`eL`, `image_logShellTilde_algHom`). Steps (1) and (2) are done in Phase 7 (`Iut/WallEquiv/IsmLog.lean`), step (3) in Phase 8 (`Iut/WallEquiv/IsmLinear.lean`).
- **Novelty**: the existence theorem is LANA's; the argument is the standard one recorded in Phase 5, and Minamide–Tsujimura prove the stronger `Ism(G_K) = ℤ_p^×`. New here is only the Lean proof on upstream's `Ism` and `latticeH`. The search for prior Lean proofs covered this repository's dependencies (`grep` for `Ism` across `Iut/` and the pinned packages); `Reconstruction.Ism` has no finite-index statement.
- **Contribution to `Wall`, `SSIneq`, `Cor312VariantHolds`, ABC**: none.

### Phase 7 — `Ism(G_K)` stabilizes the open subgroups of the log-shell (`Iut/WallEquiv/IsmLog.lean`)

Problem 8 (c), second half: steps (1) and (2) of the four listed in Phase 6. Lean sources at `41c7179ccbbe016086054993219a52428beb3e69`.

- **Step (1)** (`IsmLog.toRec_mem_Ism`): for every `K : IntermediateField ℚ_[p] (PadicAlgCl p)`, every `ι ∈ Multiradial.PrimeStrip.Ism p K` lies in upstream's `Reconstruction.Ism p (PadicAlgCl p) K`. The two models of `O^{×μ}_{\bar{ℚ}_p}` are the same type (`unitsOneBar_eq`, by `rfl`: the norm of `PadicAlgCl p` is the spectral norm `nrm`), the Galois actions agree (`galMu_eq_smul`), and the lattice of a subextension `E/K` is `latticeH p K G_E` (`mem_lattice_iff`). Hence `ismLogEquiv`, `ismLogEquiv_logShell`, `ismLogEquiv_comm` and `ismLogEquiv_mem` of `Iut/Reconstruction/Local/LogShellGalois.lean` apply to `ι`.
- **Step (2)** (`IsmLog.ismLogEquiv_mem_of_le`): for `K` finite over `ℚ_p`, `ι ∈ Ism p K`, `n : ℕ` and an additive subgroup `N ≤ shell K` of `\bar{ℚ}_p` with `p^n·y ∈ N` for every `y ∈ shell K`, `ismLogEquiv (toRec ι)` maps `N` into `N`. Here `shell K` is the image of `latticeH p K ⊤` under `a ↦ (p*)⁻¹·log a` (`ell`, through upstream `logEquivMu`); it is the IUT log-shell `Iut.logShell K p` of `K` with its canonical valuation (`coe_shell`, from upstream `image_logShellTilde`). For initial Θ-data, `coe_shell_Lv` identifies `shell L_v` with `ι(𝓘_{K_v})` for `Iut.logShell (Kv D v) (pv D v)`, the log-shell that `LocalConstruct.factorLogShell` uses (upstream `image_logShellTilde_algHom`), and `IsmV.ismLogEquiv_mem_of_le` states step (2) for `IsmV D v`, every `v ∈ V^non` of every `D : InitialThetaData.{0}`. No hypothesis beyond those in the signatures.
- **Proof route**: `latticeOf K N = {a ∈ latticeH p K ⊤ | ell a ∈ N}` contains the image of the `p^n`-th powers of the units of norm one of `K`, which have finite index (`index_powRange_ne_zero`: `(Kˣ)^m` has finite index by `IsmNorm.index_sup_powRange_ne_zero`, and an `m`-th root of a unit of norm one has norm one). So Phase 6 (`IsmNorm.mem_of_mem_of_relIndex_ne_zero`) applies to `latticeOf K N`, and `ismLogEquiv ι (ell a) = ell (ι a)` (`ismLogEquiv_ell`).
- **Labels**: `Ism`, `latticeH`, `logEquivMu`, `ismLogEquiv`, `Iut.logShell` are upstream's, with their documented model choices (no continuity on `Ism`, so the statements hold a fortiori for the paper's `Ism(G)`; `O^{×μ}` as the quotient by the torsion). The family of `N` (all additive subgroups between `p^n·𝓘_K` and `𝓘_K`) contains the `ℤ_p`-submodules used in `Ind2Fidelity.OpenStable`.
- **Verification (2026-12-05, this session)**: `lake env lean Iut/WallEquiv/IsmLog.lean` exit `0` with no warnings, also with `-Dweak.linter.mathlibStandardSet=true`; `#print axioms` on all 19 declarations of `Iut.WallEquiv.IsmLog` gives exactly `[propext, Classical.choice, Quot.sound]`. The full gate run is recorded in the pull request that adds this module.
- **Not done**: step (3), the `ℚ_p`-linearity of `ismLogEquiv ι` on `K`. Step (2) with `N = p^n·𝓘_K` gives continuity, and with additivity and the density of `ℕ` in `ℤ_p` this gives `ℤ_p`-linearity, but it needs `𝓘_K` to be `ℤ_p`-stable inside `\bar{ℚ}_p`, which is not formalized (the completion side has it: `Ind2Orbit.padicEmb_mul_mem_logShell`). Step (4), the factor automorphism `g_ι : Factor ≃ₗ[ℚ_p] Factor` through `K_v ≃ L_v` (`eL`) and `factorMk`, with `g_ι ∈ factorAut` and `OpenStable p v g_ι`. Until both are done, `openStableAut` is not shown to contain the image of (Ind2), so its zero gap (`gapOpenStable_eq_zero`) does not yet formally apply to (Ind2) alone.
- **Novelty**: the argument is Phase 5's paper argument; Minamide–Tsujimura prove the stronger `Ism(G_K) = ℤ_p^×`. New here is only the Lean proof on upstream's definitions and the identification of the two `Ism` models of this repository.
- **Contribution to `Wall`, `SSIneq`, `Cor312VariantHolds`, ABC**: none.

### Phase 8 — `ismLogEquiv ι` is `ℚ_p`-linear on `K`; statements of steps (3), (4) and `gapIsm_eq_zero` (`Iut/WallEquiv/IsmLinear.lean`, `IsmStatements.lean`, `PadicSmul.lean`)

Problem 8 (c), step (3) of the four listed in Phase 6. Lean sources at `1555692ff67730b0c3f7f60b154cf8acf6fbb66f`.

- **Statements for review** (`Iut/WallEquiv/IsmStatements.lean`, `Prop`-valued definitions): `IsmLinearStatement p K` (step 3), `IsmFactorStatement p v` (step 4: every `ι ∈ IsmAt p v h` induces, through `iota` and `factorMk`, a `g : Factor K p v ≃ₗ[ℚ_[p]] Factor K p v` with `g ∈ factorAut p v` and `OpenStable p v g`; `InducedBy h ι g` ties `g` to `ι`), and `GapIsmStatement D` (`gapWith D (ismAutFamily D.Kt) = 0`, where `ismAut p c` is the set of tensor products of factor automorphisms induced by independent elements of `Ism`). Each definition names the IUT statement it encodes ([IUTchII] Example 1.8 (iv); [IUTchIII] Proposition 1.2 (vi), Theorem 3.11 (Ind2); [IUTchIV] Theorem 1.10, Step (v)). Checks that they are not vacuous: `ismLogEquiv_one` (`ι = 1` induces the identity), `refl_mem_ismFactorAut`, `id_mem_ismAut`, and `ismAt_eq_ismV` (`IsmAt` at `sectFin v` is `IsmV D v`, by `rfl`). Without the clause `InducedBy`, `g = id` would make step 4 trivial; with it, `g` is determined by `ι`.
- **General lemma** (`Iut/WallEquiv/PadicSmul.lean`, Mathlib only): `PadicSmul.map_smul_of_continuous_padicInt` (a continuous additive map between topological `ℤ_p`-modules is `ℤ_p`-linear, by `PadicInt.denseRange_natCast`) and `PadicSmul.map_smul_of_continuous_padic` (between topological `ℚ_p`-vector spaces it is `ℚ_p`-linear, by `Padic.denseRange_ratCast` and `map_ratCast_smul`), with `toPadicLinearMap`. This is the `p`-adic analogue of Mathlib's `map_real_smul`; Mathlib at the pinned revision has no `p`-adic version (searched for users of `map_ratCast_smul` and `denseRange_ratCast`).
- **Step (3)** (`IsmLinear.ismLogEquiv_smul`, `IsmLinear.ismLinearStatement`): for `K : IntermediateField ℚ_[p] (PadicAlgCl p)` with `[FiniteDimensional ℚ_[p] K]`, `ι ∈ Multiradial.PrimeStrip.Ism p K`, `c : ℚ_[p]` and `y ∈ K`, `ismLogEquiv (toRec ι) (c • y) = c • ismLogEquiv (toRec ι) y`. `IsmLinear.linearEquiv` packages the restriction as `K ≃ₗ[ℚ_[p]] K`. `IsmLinear.IsmV.ismLogEquiv_smul` and `IsmV.linearEquiv` state it for `IsmV D v` on `L_v`, for every `v ∈ V^non` of every `D : InitialThetaData.{0}`. No hypothesis beyond those in the signatures.
- **Proof route**: `ismLogEquiv` maps `K` into `K` (upstream `Reconstruction.ismLogEquiv_mem` with `E = ⊥`). On the valued side, for an abstract `p`-adic field `k` and `f : k →ₐ[ℚ_p] \bar{ℚ}_p`, the preimage of the unit ball lies in `Iut.logShell k p` (`mem_logShell_of_norm_le_one`, from upstream `closedBall_subset_logShell` and `hball_auto`), and the log-shell is bounded in `\bar{ℚ}_p` (`exists_norm_pow_mul_le_of_mem_logShell`, from `logShell_isBounded`). With `coe_shell` this places `shell K` between the unit ball of `K` and `p^{-m}` times it (`mem_shell_of_norm_le_one`, `exists_norm_pow_mul_le`). Step (2) with `N = p^n·shell K` (`exists_ismLogEquiv_pow_mul`) then gives continuity at `0` of the restriction `K →+ K` (`continuous_restrict`), and the general lemma gives `ℚ_p`-linearity.
- **Labels**: `Ism`, `ismLogEquiv`, `Iut.logShell`, `Factor`, `factorAut`, `gapWith` are upstream's or earlier phases', with their documented model choices. Continuity on each `K` is proved, not assumed.
- **Failed or replaced attempts**: (a) the route planned in Phase 7, `ℤ_p`-linearity from the `ℤ_p`-stability of `𝓘_K` inside `\bar{ℚ}_p`, was not needed: boundedness and the unit ball suffice for continuity, and density of `ℚ` in `ℚ_p` replaces the stability. (b) Stating the bounds directly on `K` failed: with `Reconstruction.PadicSub` open, `K` has two norm structures, that of its canonical valuation (`Valued.toNormedField`, used by `Iut.logShell`) and the restriction of the norm of `\bar{ℚ}_p` (`SubfieldClass.toNormedField`, used for the topology of `K`), which are not definitionally equal, so Mathlib lemmas such as `isBounded_iff_forall_norm_le` elaborated against the wrong one. Moving the valued argument to an abstract `k` with an embedding avoids the clash.
- **Comparison with `adamrsophie/IUTLean`** (GPL-3.0, read at `7d3b550`, not copied; [review](prior-art/reviews.md#p8-iutlean-ism)): its `ismFiniteLevel` builds `ℤ_p`-linearity into the definition and takes the lattice form of the local existence theorem as a named hypothesis (`ismRigidClassFieldClaim`). Here linearity is derived from upstream's non-continuous `Ism`, and the existence theorem is LANA's `PadicField.existence` (Phase 6). Its unconditional rigidity of a finite free `ℤ_p`-module (`ismRigid_scalar`) corresponds to Phase 5's `exists_eq_smul_of_openStable`.
- **Verification (2026-12-07, this session)**: `lake env lean` on the three new modules exit `0` with no warnings; `#print axioms` on `IsmLinear.ismLogEquiv_smul`, `linearEquiv`, `IsmV.ismLogEquiv_smul`, `IsmV.linearEquiv`, `continuous_restrict`, `PadicSmul.map_smul_of_continuous_padic` and `map_smul_of_continuous_padicInt` gives exactly `[propext, Classical.choice, Quot.sound]`; `./scripts/local_check.sh` on the touched files passed (`lake build --wfail` of `Iut` and the four modules, root imports, `audit_trust.sh`, and the axioms of all 90 public declarations of `IsmLinear`, `IsmLog`, `IsmStatements` and `PadicSmul` within the standard three); `lake exe mk_all --lib Iut --git` produces the same imports as `Iut.lean` (header kept). The full gate run is recorded in the pull request.
- **Not done**: step (4) (`IsmFactorStatement`) and `GapIsmStatement` (separate pull request). The ingredients now in place are `IsmLinear.IsmV.linearEquiv` (step 3), `IsmLog.IsmV.ismLogEquiv_mem_of_le` (step 2), `IsmLog.coe_shell_Lv` and upstream `ismLogEquiv_logShell`. `gapIsm_eq_zero` would then follow from `ind2TermWith_eq_zero_of_image_subset` as `gapOpenStable_eq_zero` does, using `id_mem_ismAut`.
- **Novelty**: Minamide–Tsujimura prove the stronger `Ism(G_K) ≅ ℤ_p^×` on paper. New here is only the Lean bridge on upstream's definitions, in which the continuity that IUTLean assumes is derived.
- **Contribution to `Wall`, `SSIneq`, `Cor312VariantHolds`, ABC**: none.

---

## 5. Falsified / Rejected Hypotheses & Dead Ends

1. **Rejected**: *"Passing from `ivLabels` to the literal `(Ind1)`-union `litLabels` (`Cor312LiteralHolds`) might average away or shrink `ind2Term`."*
   - **Falsified in Lean**: `WallEquiv.ind2Term_le_ind2TermLit` (`Unexplored.lean`) proves `ind2Term ≤ ind2TermLit`.
2. **Rejected**: *"The natural inclusion chain of `(Ind2)` subgroups is `unitScalarAut ⊆ fieldAut ⊆ tensorAut ⊆ latticeAut`."*
   - **Falsified in Lean**: `Ind2Tiers.not_unitScalarAut_subset_fieldAut` proves `-1 ∈ unitScalarAut \ fieldAut` and `unitScalarAut ∩ fieldAut = {id}`. The true hierarchy is the diamond `unitScalarAut ∪ fieldAut ⊆ fieldUnitAut ⊆ tensorAut ⊆ latticeAut`.
3. **Rejected**: *"Under `tensorAut`, `gap D` might vanish or `ind2Term` might vanish at unramified bad primes for genuine `InitialThetaData`."*
   - **Refuted in Lean**: `WallEquiv.ell_dvd_ramIdx_of_bad` (`Ind2Orbit.lean`) forces `D.ℓ ∣ ramIdx D.Kt v` at every bad place, and `WallEquiv.gap_pos` proves `0 < gap D` unconditionally for every genuine `InitialThetaData`.
4. **Rejected**: *"One-sided Kummer drift (`chainModel` at `k = s - 1`, or proving `0 ≤ logVol(hull(VC(I)))`) or adding `0 ≤ V` + `R ≤ C - s'·a` to `Thm311Package` suffices to prove `Corollary312Variant` or `SSIneq`."*
   - **Refuted in Lean**: `NonDerivable.exists_package_rowWall_not_var` (`Unexplored.lean`) and `NonDerivable.bounded_nonDerivability` (`ContainerAndWall.lean`) prove neither suffices inside `Thm311Package`.
5. **Rejected**: *"In `Ind2Tiers.ind2Term_eq_zero_of_odd_unramified`, assuming `∀ w ∣ p, ramIdx w = 1` applies at bad primes."*
   - **Clarified by cross-audit**: By `WallEquiv.ell_dvd_ramIdx_of_bad` (`Ind2Orbit.lean`), that global unramified condition excludes `p ∈ D.badChars` for genuine `D`. Only the single-place hypothesis `ramIdx (ind2Place D i p c) = 1` (`WallEquiv.ind2Term_eq_zero_of_unramified` (`Ind2Orbit.lean`)) is non-vacuous at mixed-profile bad primes.

---

## 6. Cross-Agent Audit & Verification Record

### Initial audit (2026-12-02)

- **Lean modules**: `Unexplored.lean`, `Ind2Orbit.lean`, `Ind2Tiers.lean`, `ContainerAndWall.lean`, and `Synthesis.lean` contain no `sorry`, `admit`, `axiom`, or `Prop`-field structures (`./scripts/audit_trust.sh`, `./scripts/shell_lint.sh --ratchet`). `scripts/AuditIutAxioms.lean` (run by `./scripts/audit_axioms.sh`) checks every public declaration of every `Iut.*` module, including these five, against `[propext, Classical.choice, Quot.sound]`; the 17 theorems of `Synthesis.lean` were also checked individually with `#print axioms`.
- **Documentation**: every backticked Lean identifier in the project sections of `README.md` and in `AGENTS.md`, `CONTRIBUTING.md`, `ROADMAP.md`, `OPEN_PROBLEMS.md`, and this file was resolved against the compiled environment (`import Iut`), and every `file:line` citation was checked against the tracked file.
- **Full pipeline**: `bash .orchestra/validation.sh` passed (exit `0`) on commit `e0706fe`: root imports and headers, `lake build --wfail`, `shell_lint.sh --ratchet` (`allowlisted as new: 0`), `check_comparator_signature.sh`, `audit_trust.sh`, and `audit_axioms.sh` (`Iut manifest covers 32768 declaration(s)`; the only `sorryAx` is the reviewed placeholder of `Comparator/Challenge.lean`, and the theorem exported by `Comparator/Solution.lean` depends only on the standard axioms). This entry covers the five modules listed above. Commits after it up to `7a3dc7c` change only comments and Markdown; `aca2eb7` added `Iut/WallEquiv/Ind2Fidelity.lean` (Phase 5). Later full runs are recorded under "Axiom and validation record" below.
- **Known non-blocking debt**: `Ind2Tiers.lean` restates a few local helpers that also exist in `Ind2Orbit.lean` (`padicEmb_mul_mem_logShell`, `logShell_add_mem`; the two files do not import each other) and `ind2Term_eq_zero_of_scalarScale'` (same statement as `ind2Term_eq_zero_of_scalarScale` in `Unexplored.lean`). The upstream notes `Iut/WallEquiv/README.md` and `Iut/WallEquiv/VcI.md` are kept unchanged and predate `ind2Term_eq`, `gap_pos`, and `logVol_hull_vcI_nonneg`.

### Axiom and validation record

- **Cloud full gate run on PR #2 (2026-12-02)**: `./scripts/cloud_ci.sh` (whitespace of the changes, then `.orchestra/validation.sh`) passed in a Claude cloud session (4 cores) on `5d31b3d567bd2246cf344645c215df5b9d55f864`, the head of PR #2, whose tree is identical to the merge commit `0f5dbae`: `lake build --wfail` (12,390 jobs), `shell_lint.sh --ratchet` (0 new `Prop` fields), `check_comparator_signature.sh`, `audit_trust.sh`, and `audit_axioms.sh` (all 32,791 `Iut` declarations, `Ind2Fidelity` included, with no `sorryAx` and no non-standard axioms). The cold build ran over three resumed runs; the final `AuditIutAxioms.lean` pass was run on its own on the same commit and clean tree. The record is in the PR #2 description.
- **Cloud gate runs on PR #3 (2026-12-04)**: `./scripts/cloud_ci.sh` passed in a Claude cloud session (4 cores) at `ba4cb04` from an empty `.lake` (12,390 jobs, 9 h 28 min of wall time in five resumed parts), at `ba9370d` with the audits side by side (10 min 58 s), and at the PR head `3bc46c9377d641b73e3efadb398fea51fe40a308` (11 min 9 s). Against `0f5dbae`, these commits change the header comment lines of the six added modules and of `Iut.lean`, the gate scripts and Markdown; no Lean statement, proof or definition. The table is in the PR #3 description. The run on the commit that merges PR #3 with `dfe74b7` is recorded in the pull request that carries that merge.
- **Cloud gate run on the research branch after PRs #14 and #15 (2026-12-06)**: `./scripts/cloud_ci.sh` passed at `879a7365af262adb3b18d03a5b3dfe1528625d17` in 21 min 38 s (4 cores). Lake outputs of the unchanged modules were restored from the object-store cache saved at `7eb214a` and not recompiled; `Iut.WallEquiv.IsmNorm`, `Iut.WallEquiv.IsmLog` and `Iut` were rebuilt. `audit_axioms.sh`: the 144 declarations of `Iut4Sec1` and the 32,871 of `Iut` depend only on `[propext, Classical.choice, Quot.sound]`; `shell_lint.sh --ratchet` reported 0 new `Prop` fields.
- **`Synthesis` sources audited at commit** `4f2750045e9d0749d4ff6f05825c8140d849079d` (Lean sources unchanged through `7a3dc7c`). The later `Ind2Fidelity.lean` module (added in `aca2eb7`, 14 declarations) is recorded separately under Phase 5.
- **`#print axioms`** (`import Iut`, `lake env lean`, `XDG_CACHE_HOME="$PWD/.cache-home"`, `LC_ALL=C`) on all 17 theorems of `Iut.WallEquiv.Synthesis` (`gap_ne_zero`, `not_forall_ind2Term_eq_zero_of_bad`, `not_scalarScale_of_isBadK`, `not_forall_scalarScale_of_bad`, `ss_imp_variant_lt`, `gapField_lt_gap`, `gapFieldUnit_lt_gap`, `exists_tensorAut_not_fieldUnitAut`, `shiftMax_eq_gap_sub`, `neg_s_mul_a_lt_shiftMax`, `not_thetaShift_shiftAlg_shiftMax`, `exists_lgpLaw_wall_not_thetaShift_iff_variant`, `shiftAlg_setTransport`, `not_apt_shiftAlg`, `gap_add_logVol_hull_vcI`, `gap_lt_rhs_add`, `summary`): each depends on exactly `[propext, Classical.choice, Quot.sound]`.
- **Full `bash .orchestra/validation.sh`**: an earlier run on `1e87a98` (before the `Synthesis.lean` and docstring commits) exited 0. The subsequent runs at `e0706fe`, `5d31b3d`, the PR #3 commits and `f2950c5` have their own entries in this section.

### Two results for independent review (2026-12-05)

At `085217322d67d952b50bc29a7bdd9c35dac12fb8`, the Lean sources, toolchain and dependency lock match the GitHub research revision `0f5dbae7bf65bd9bf1e975ed025ecc9579264c0b`. A targeted `lake build --wfail +Iut.WallEquiv.Ind2Fidelity` and the following lookups succeeded in the prepared environment.

| Declaration | Scope checked | `#print axioms` |
|---|---|---|
| `Iut.WallEquiv.gap_pos` | All formal `D : InitialThetaData`, using the `tensorAut` family in `gap D`. | `[propext, Classical.choice, Quot.sound]` |
| `Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero` | The family `openStableAutFamily D.Kt` in `gapWith`. | `[propext, Classical.choice, Quot.sound]` |

Problem 8(c) remains the formal bridge from `Ism` to `OpenStable`. These checks introduce no new theorem. [Source references and reproducible commands](.github/README.md)

### Reproduction & Audit Commands

```bash
export XDG_CACHE_HOME="$PWD/.cache-home"
export LC_ALL=C

# Full upstream validation pipeline (clean worktree, mk_all check, cache get,
# lake build --wfail, shell_lint --ratchet, check_comparator_signature, audit_trust, audit_axioms)
bash .orchestra/validation.sh
```

Individual `#print axioms` verification for all new modules is executed against `import Iut` via `lake env lean --stdin` and checks that every main theorem depends only on `[propext, Classical.choice, Quot.sound]`.

### M1 local build verification (2026-12-05)

At `f2950c5bebb35d91ec6511aab26b0996a6db0563`, `./scripts/cloud_ci.sh` passed in 833 seconds on the M1 with a warm build directory. The Lean sources match `0f5dbae7bf65bd9bf1e975ed025ecc9579264c0b`. The audit covered 32,791 public declarations in `Iut` and 144 in `Iut4Sec1`. The Challenge and Solution signatures matched.

In the Solution environment the audited implication is `Iut.Cor312VariantHolds → ABC`. A separate `#print axioms Iut.abc_of_cor312Variant` at the same commit returned `[propext, Classical.choice, Quot.sound]`. The Challenge audit recorded the expected `sorryAx` on its statement placeholder. The build measurements and cache experiments are recorded in the [local build plan](Plans/LocalBuildAcceleration.md).

### Parallel axiom audit on M1 (2026-12-06)

At `f2ea3b22c924ff3733f07f0109fd38036b0b7b60`, the merge of research revision `879a736` with PR #6 at `ed283d4`, `IUT_AUDIT_JOBS=2 ./scripts/local_check.sh full` passed in 11 min 33 s on a warm M1 checkout. Each library's compiled manifest matched the list written by its dependency audit, covering 32,871 public declarations in `Iut` and 144 in `Iut4Sec1`. Both Comparator audits passed.

In the `Solution` environment, `#check Iut.abc_of_cor312Variant` gave `Iut.Cor312VariantHolds → ABC`, and `#print axioms Iut.abc_of_cor312Variant` reported `[propext, Classical.choice, Quot.sound]`.

### Prebuilt outputs and a fresh M1 clone (2026-12-06)

- **One set of outputs serves Linux and macOS.** Lake 4.32.0 on x86_64 Linux (Ubuntu 24.04 in a container) ran `lake build --no-build` over the M1's build directory at `dfe74b7` (Lean sources identical to `0f5dbae`), mounted read-only at the same path: all 12,390 jobs were up to date, exit 0. By default Lake mixes no platform into a module's trace, so outputs built on either system are up to date on the other.
- **Release `lake-cache`** (prerelease of this private repository): the outputs of `879a7365af262adb3b18d03a5b3dfe1528625d17`, built on the M1 with `lake build --wfail` (exit 0, no warnings) and packed with `scripts/lake_cache_pack.py`. deps: 775,441,356 bytes, SHA-256 `03f498e7dad7946d752aa8cb43dce02c8b110ab563122ba50d8bc893905cbc4b`; iut: 223,469,969 bytes, SHA-256 `1307975fe5926ad29baa94c4aafcdb6e64c5638c5c3babd111fed5a92a2cd713`. The gates passed at this commit in a cloud session on 2026-12-06 (recorded with PR #16). A restored `.olean` is not rechecked by the kernel, so merges still rely on the gates run without restored outputs. On 2026-12-09 the release was refreshed with the outputs of `0ed4b10` (next section).
- **Fresh clone on the M1 (16 GB), one run each.** `./scripts/local_check.sh setup` brought a new clone to `lake build --no-build` reporting all 12,392 jobs up to date (no rebuild) in 2 min 51 s with the toolchain installed (at `6743c88`) and in 4 min 37 s from an empty elan home (at `6e794fc`, toolchain fetched in 92 s). Both runs then reproduced `Iut.WallEquiv.gap_pos` and `Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero` with `[propext, Classical.choice, Quot.sound]`; the record was ready after 3 min 41 s and 5 min 39 s. At the final commit `4f82c10` (failure handling fixed after review), a third run with the toolchain installed took 3 min 18 s and 4 min 6 s, the difference being a slower download (5.5 MiB/s). In an x86_64 Ubuntu 24.04 container, setup fetched and verified the Linux toolchain, the Mathlib cache and the outputs, then ran out of the host's disk while unpacking; a complete Linux setup was not yet confirmed (it was on 2026-12-09, next section). Stage times are in the [local build plan, Phase 6](Plans/LocalBuildAcceleration.md).

### Refreshed release outputs and a fresh Linux clone (2026-12-09)

- **Fresh Linux clone.** In a cloud container (Ubuntu 24.04, x86_64, 4 cores, 16 GiB), a fresh clone of `0ed4b10` with an empty elan home passed `./scripts/local_check.sh setup` 2 min 24 s after `git clone` started. The release then held the outputs of `0677c951`, so Lake rebuilt with `lake build --wfail` the 5 modules changed since (`PadicSmul`, `IsmLog`, `IsmStatements`, `IsmLinear` and `Iut`, 36 s) and found all 12,395 jobs up to date. Stage times are in the [local build plan, Phase 6](Plans/LocalBuildAcceleration.md).
- **Release `lake-cache` refreshed** with the outputs of that checkout, at `0ed4b10397a31f062e3504f7900649504fa8e372`. `./scripts/cloud_ci.sh --full` passed on it in 13 min 25 s, a PASS that includes the restored outputs: the 32,933 public declarations of `Iut` and the 144 of `Iut4Sec1` depend only on `[propext, Classical.choice, Quot.sound]`. Packed with `scripts/lake_cache_pack.py` and uploaded from the M1: deps 776,532,935 bytes, SHA-256 `3d5c6bdf7604b84164271e8873a727645eadc1cf3a9e0d6d395a0a779405de2c`; iut 224,068,913 bytes, SHA-256 `29c900bba521e0a05b95db80eaf65491553b9dfdf5659985802cf9d53be8a778`. The 26,864 unpacked files are `.olean`, `.ilean`, `.c`, `.ir`, `.trace` and `.hash` files, with no executable, no absolute path, no Gmail address, no owner name and no token-like string. The tag `lake-cache` still points at `0677c951`. A restored `.olean` is not rechecked by the kernel.
- **No rebuild after the refresh.** A fresh clone of `80ab56c` (documents only on top of `0ed4b10`) passed `setup` from the release in 2 min 34 s after `git clone` started, with the toolchain already installed: all 12,395 jobs up to date, 0 modules rebuilt. These outputs were built on Linux. Restoration on the M1 was subsequently tested on December 12 (below).

---

### Beta source snapshot check (2026-12-12)

The Lean sources, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` match staging tag `v0.1.0-beta` at `0ed4b10397a31f062e3504f7900649504fa8e372`. The checkout at `ad8a0c852335556c453e02cff0e4533c8e952bf3` includes the December 9 cache notes. On macOS arm64, `IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup` reused an existing build with 12,395 current jobs. No fresh compilation is inferred from this run.

| Declaration checked by `#print axioms` | Scope for each `D : InitialThetaData` | Output |
|---|---|---|
| `Iut.WallEquiv.gap_pos` | `0 < gap D` for the enlarged `tensorAut` family | `[propext, Classical.choice, Quot.sound]` |
| `Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero` | `gapWith D (openStableAutFamily D.Kt) = 0` for the open-stable family | `[propext, Classical.choice, Quot.sound]` |

A second run used a fresh local clone of `ad8a0c852335556c453e02cff0e4533c8e952bf3` with the candidate `local_check.sh` and `setup_record.py`, an installed toolchain and authenticated access to `lake-cache`. On an Apple M1 with 16 GiB and four Lean threads, setup took 229 s after cloning. The 954 MiB archives built on Linux at `0ed4b10` passed both SHA-256 checks. Lake reported all 12,395 jobs current with zero rebuilds. Both declarations reproduced the outputs in the table. This run tested the private release download, not anonymous access.

No Lean theorem, hypothesis, failed mathematical attempt or dependency pin changed. [The December 12 prior-art review](prior-art/reviews.md#p8-fixed-ism) concerns a related construction. Step 4 and `GapIsmStatement` remain open in this tree.

## 7. Concrete Next Research Targets

See [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md) for full specifications of the 8 open problems ready for independent contributors:
1. `ShellExcessAdditive` (`Iut/WallEquiv/VcI.lean:631`)
2. `PacketIndexFormulaGalois` & general `μ^log(R_I) = -½(d_I - d_T) log p` (`Iut/WallEquiv/VcI.lean:640`)
3. The log-shell scaling exponent `κ = logShellExp` (hence the exact `ind2Term`) at wild places and at `p = 2` (`Iut/WallEquiv/Ind2Orbit.lean:485`)
4. Exact archimedean defect `archDefect = log(N!)/(2N)` (`Iut/WallEquiv/Gap.lean:459`)
5. Whether the multi-container constraints force the Scholze–Stix wall without `ThetaShift` (`Iut/Wall/MultiContainer.lean`, `Iut/Wall/MultiConstraints.lean`)
6. Fiber-uniformity boundary between `Cor312LiteralHolds` and `Cor312VariantHolds` (`Iut/Concrete/Literal.lean`)
7. `ℓ`-growth sensitivity of `Theorem110Invariants.theorem110` (upstream Issue #1), plus the upstream-documented `CyclicGraphBoundHyp` and `tate_nondegenerate` gaps
8. An (Ind1)-faithful tier: the maps `α_+` induced by automorphisms of `G_v`, and whether its gap equals `gap D` (Urahigashi's Theorem 7.1 at small places; unknown at wild places and `p = 2`); plus the formal bridge from `Multiradial.PrimeStrip.Ism` to `Ind2Fidelity.OpenStable` (first half in Phase 6: `IsmNorm.map_eq_of_relIndex_ne_zero`; steps (1) and (2) of the `log` transport in Phase 7: `IsmLog.ismLogEquiv_mem_of_le`; step (3), the `ℚ_p`-linearity, in Phase 8: `IsmLinear.ismLogEquiv_smul`; step (4), the comparison with `Factor`, and `gapIsm_eq_zero` remain, stated in `IsmStatements.lean`)
