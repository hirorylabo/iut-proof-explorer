# IUT Proof Explorer

[日本語ガイド](../docs/ja.md) · [Run Lean](#reproduce-the-two-results) · [Open problems](../OPEN_PROBLEMS.md) · [Research log](../RESEARCH.md) · [Release notes](../RELEASE_NOTES.md)

**Which local symmetries change the gap between two log-volume bounds?** IUT Proof Explorer studies this question in Lean 4. The same initial Θ-data give different answers when we change the allowed automorphisms.

| Allowed automorphisms | Result for every `D : InitialThetaData` in the formalization | Lean proof |
|---|---|---|
| The enlarged `tensorAut` family | The gap is strictly positive | [`gap_pos`](../Iut/WallEquiv/Ind2Orbit.lean#L1624-L1628) |
| Factor automorphisms that preserve each open sublattice of the log-shell | The gap for this family is zero | [`gapOpenStable_eq_zero`](../Iut/WallEquiv/Ind2Fidelity.lean#L299-L301) |

The two rows use different definitions of the gap. Toshihisa Urahigashi gave the [written calculation](https://doi.org/10.5281/zenodo.24039377) and [clarified the family it uses](https://github.com/lana-agents/iut/issues/2). This fork checks the results on the types of [`lana-agents/iut`](https://github.com/lana-agents/iut/tree/b4a9966ffe09b5019b57e05b2497972b22799e4a).

**What remains open?** For Problem 8(c), the first three steps include [`ℚ_p`-linearity](../Iut/WallEquiv/IsmLinear.lean). Step 4 asks whether the action of `Ism` induces the required automorphism of each factor. [`IsmFactorStatement` and `GapIsmStatement`](../Iut/WallEquiv/IsmStatements.lean) state the remaining targets. The zero in the second row alone does not answer this question. [Related work in fixed coordinates](../prior-art/reviews.md#p8-fixed-ism)

**Scope of the ABC result.** The [inherited proof](../Comparator/Solution.lean) checks only `Iut.Cor312VariantHolds → _root_.ABC`. The [variant](../Iut/Cor312/Statement.lean) is a hypothesis. This project does not verify IUT or prove that hypothesis, the general wall inequalities or the ABC conjecture.

## Reproduce the two results

Use Git, [elan](https://github.com/leanprover/elan), Python 3, curl, tar and zstd. Allow about 2 GB of downloads and 12 GiB of free space, or 16 GiB if elan needs to install Lean. In a Git checkout, run

```sh
IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
```

Look for `PASS` and the two theorem names in `.lake/setup/record.md`. Both should report `[propext, Classical.choice, Quot.sound]`. The command stops if a build would be needed. [Setup, a smaller example and the source build](../README.md#run-a-small-example-or-contribute-a-lemma)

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
