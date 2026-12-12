# IUT Proof Explorer · v0.1.0-beta source snapshot

**Updated 2026-12-12** · [日本語](docs/ja.md) · [Reproduce](#reproduce) · [Limitations](#known-limitations)

## Overview

IUT Proof Explorer is an independent Lean 4 research fork of [`lana-agents/iut`](https://github.com/lana-agents/iut) (Apache-2.0, LANA Project). It studies how the choice of local automorphisms and hypotheses changes the log-volume inequalities in the formalization of Inter-universal Teichmüller theory. This snapshot preserves the Lean sources and dependency pins of the December 8 beta. The snapshot adds a Japanese guide, the December 12 [prior-art comparison](prior-art/reviews.md#p8-fixed-ism), macOS cache fixes and a correction to how setup reports existing builds. The paper is linked separately. No mathematical claim has been added.

The fork is not affiliated with or endorsed by the LANA Project. Attribution and the list of changed files are in [`NOTICE`](NOTICE).

## What is included

From upstream (unchanged in substance): the initial Θ-data (`InitialThetaData`), the IUT IV §1 library (`Iut4Sec1`), the Corollary 3.12 variant strand, the wall definitions, the pinned LANA dependencies, and the Comparator proof `Iut.abc_of_cor312Variant`.

Added by this fork, under `Iut/WallEquiv/` (the exact file list is in [`NOTICE`](NOTICE); the research log is [`RESEARCH.md`](RESEARCH.md)). "Genuine `D`" means every `D : InitialThetaData` in the formalization; "model" means the formal abstraction named in the row.

| Module | Main declarations | Scope |
|---|---|---|
| `Ind2Orbit.lean` | `LocalConstruct.leastHull_orbitUnion_incl`, `WallEquiv.ind2Term_eq`, `ind2Term_eq_zero_iff`, `ind2Term_pos_of_isBadK`, `gap_pos`, `gap_le_sum_log_add`, `gap_le_sum_log_of_tame` | Genuine `D`, with `gap` defined through the enlarged `tensorAut` family |
| `Ind2Tiers.lean` | `not_unitScalarAut_subset_fieldAut`, `tier_chain`, `gapField_eq_zero`, `gapUnitScalar_eq_zero`, `gapFieldUnit_eq_zero`, `exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero`, `scalarScale_of_qroot` | Genuine `D`; compares families of automorphisms inside the formalization. `scalarScale_of_qroot` assumes that the scaling root is the image of an element of `ℚ_p` |
| `Unexplored.lean` | `gap_eq_zero_iff_ind2Term`, `ind2Term_le_ind2TermLit`, `NonDerivable.exists_package_rowWall_not_var` | Genuine `D` for the gap statements; the `RowWall` drift counterexample lives in the `Thm311Package` model |
| `ContainerAndWall.lean` | `ContainerAndWall.logVol_hull_vcI_ge`, `logVol_hull_vcI_pos`, `NonDerivable.bounded_nonDerivability`, `xi_forced_iff_linear`, `Wall.shiftAlg`, `exists_wall_not_thetaShift` | `logVol_hull_vcI_ge` for genuine `D`. The non-derivability results quantify over `Thm311Package` models. `shiftAlg` and `exists_wall_not_thetaShift` are stated for a genuine `D` but are about algorithms in the `EtaAlg` model, not the algorithms of the papers. `exists_wall_not_thetaShift` assumes `Corollary312Variant` and `¬ SSIneq D` |
| `Synthesis.lean` | `Synthesis.ss_imp_variant_lt`, `not_forall_ind2Term_eq_zero_of_bad`, `gapField_lt_gap`, `gap_lt_rhs_add`, `not_thetaShift_shiftAlg_shiftMax`, `not_apt_shiftAlg` | Consequences of `gap_pos` for genuine `D` (`ss_imp_variant_lt` assumes `SSIneq D`); the `shiftAlg` statements are about algorithms in the `EtaAlg` model |
| `Ind2Fidelity.lean` | `Ind2Fidelity.gapOpenStable_eq_zero`, `exists_eq_smul_of_openStable`, `gapOpenStable_lt_gap` | Genuine `D`, for the factor automorphisms that stabilize each open sublattice of the log-shell (`OpenStable`) |
| `IsmNorm.lean`, `IsmLog.lean`, `IsmLinear.lean`, `PadicSmul.lean` | `IsmNorm.map_eq_of_relIndex_ne_zero`, `IsmLog.toRec_mem_Ism`, `IsmLog.ismLogEquiv_mem_of_le`, `IsmLinear.ismLogEquiv_smul`, `PadicSmul.map_smul_of_continuous_padic` | Steps 1 to 3 of [Problem 8(c)](OPEN_PROBLEMS.md), on upstream's definitions, for `K` finite over `ℚ_p`: `Ism` stabilizes the open subgroups of the log-shell, and `ismLogEquiv` is `ℚ_p`-linear on `K`. `PadicSmul` is a general lemma that uses only Mathlib: a continuous additive map between topological `ℚ_p`-vector spaces is `ℚ_p`-linear |
| `IsmStatements.lean` | `IsmStatements.IsmFactorStatement`, `GapIsmStatement` | Step 4 of Problem 8(c) and the zero gap for the image of (Ind2), **stated** as `Prop`-valued definitions for review, not proved. The bridge to `OpenStable` is not complete; see `OPEN_PROBLEMS.md` for the current status |

The two results meant for independent review are `Iut.WallEquiv.gap_pos` (`0 < gap D`, positive for the enlarged `tensorAut` family) and `Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero` (zero for `openStableAutFamily`). The two statements do not contradict each other: they concern different families of automorphisms. [Review instructions and reproduction commands](.github/README.md)

Also added: `scripts/local_check.sh` (a local gate runner with a fast `setup` from prebuilt outputs), `scripts/lake_cache_*.py` (packing and fetching the prebuilt Lake outputs), `scripts/prior_art_check.sh`, the open problems in [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md), the index of related work in [`PRIOR_ART.md`](PRIOR_ART.md), attempt records in [`attempts/`](attempts/README.md), and issue forms.

## What this release does not claim

- `Iut.abc_of_cor312Variant` (`Comparator/Solution.lean`) verifies only the conditional implication `Iut.Cor312VariantHolds → _root_.ABC`. Nothing here proves `Cor312VariantHolds`, `Wall`, `Wall.SSIneq` in general, or the ABC conjecture. The repository does not verify IUT.
- Theorems about `Thm311Package`, `MultiContainer`, `EtaAlg` and `LogThetaLattice` hold in those formal models. This includes statements about `EtaAlg` algorithms for a given genuine `D`: they concern the abstraction, not every algorithm one could define from the papers. They are not statements in Mochizuki's IUT papers. Relating a model to the papers needs a separate mathematical argument.
- `gap_pos` is a statement about the enlarged `tensorAut` family used by the formalization. It is not shown to describe the indeterminacies (Ind1) and (Ind2) of IUT III exactly; that comparison is open ([Problem 8](OPEN_PROBLEMS.md)).
- The axiom audit reports the logical dependencies of the proofs; it does not check that a statement matches the intended mathematics. Every extra hypothesis appears in the theorem signature.

## Verification

| Item | Value |
|---|---|
| Original beta | Staging commit `0ed4b10397a31f062e3504f7900649504fa8e372`, on top of `f41cf0bf1eb34468c1ae78b087d6a46437f4ab3c`. These identify provenance. Use the revision of your checkout when reporting a run. |
| Gate results (`./scripts/cloud_ci.sh` or `.orchestra/validation.sh`: root imports, `lake build --wfail`, shell lint, Comparator signature, trust audit, axiom audit) | Original verification on the tree of `f41cf0b` passed on 2026-12-07 with `IUT_AUDIT_JOBS=2 ./scripts/local_check.sh full` (which runs `scripts/cloud_ci.sh`) on an Apple M1 with 16 GB |
| Declarations audited for axioms | 32,933 public declarations of `Iut` and 144 of `Iut4Sec1`; `Iut.abc_of_cor312Variant`, exported by `Comparator/Solution.lean`, in its separate environment; and the trusted import closure of `Comparator/Challenge.lean` (11,586 modules) |
| Lean toolchain | `leanprover/lean4:v4.32.0` |
| Mathlib | `v4.32.0` |

Every audited declaration may depend only on `propext`, `Classical.choice` and `Quot.sound`. The gates reject `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `ofReduceBool`, `implemented_by` and `unsafe` in tracked `.lean` files (the single reviewed placeholder is in `Comparator/Challenge.lean`).

## Known limitations

- **Lean kernel.** Lean `v4.32.0` has a [known soundness issue](https://github.com/leanprover/lean4/issues/14576) fixed in [`v4.32.2`](https://github.com/leanprover/lean4/releases/tag/v4.32.2). The trust and axiom checks do not rule out that class of defect. No successful recheck on the patched toolchain is claimed here.
- **Source history.** The snapshot omits earlier Git objects and the IUT IV paper and extracts. [Reading guide](references/README.md) · [History notation](RESEARCH.md)
- **Prebuilt outputs.** Setup checks hashes and reuses `.olean` files without a kernel recheck. Use a separate clean checkout and the [source build](README.md#run-a-small-example-or-contribute-a-lemma) to build the LANA dependencies and this project from source.
- **Platforms.** Setup has run on Apple silicon and Ubuntu 24.04 x86_64. Timings depend on the network and caches. [Measurement history](Plans/LocalBuildAcceleration.md)

## Reproduce

In a Git checkout with [elan](https://github.com/leanprover/elan), Python 3, curl, tar and zstd, run

```sh
git rev-parse HEAD
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

Allow about 2 GB for downloads and 12–16 GiB of free disk space. Verify both theorem names in `.lake/setup/record.md`. If the cache is inaccessible or stale, see [setup and fallback instructions](README.md#setup). [Inspect both theorem types](.github/README.md#reproduce-the-two-results)

## Get involved

Mathematicians, Lean developers and people working with coding agents are welcome. Start from [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AGENTS.md`](AGENTS.md).

- **Source or attribution correction:** open an issue with the *Report a source or attribution correction* form; no Lean needed.
- **Related work:** look up the problem in [`PRIOR_ART.md`](PRIOR_ART.md) and run `./scripts/prior_art_check.sh --topic P8 --review`.
- **A lemma or counterexample:** pick a target in [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md), check [`attempts/`](attempts/README.md), and reserve it with the *Claim a target* form before writing Lean ([how to claim](CONTRIBUTING.md#claim-a-target)).
- **Reproduction report:** paste the record that `./scripts/local_check.sh setup` prints into the *Report a reproduction* form.

Review is best-effort and volunteer-run. Pull requests go to this repository, never to upstream `lana-agents/iut`.

## License and attribution

Apache License 2.0 ([`LICENSE`](LICENSE)). This work is a modified version of `lana-agents/iut` (Copyright (c) 2026 LANA Project), based on upstream commit `b4a9966ffe09b5019b57e05b2497972b22799e4a`. Files changed or added relative to that commit are listed in [`NOTICE`](NOTICE). To cite this software, see [`CITATION.cff`](CITATION.cff).
