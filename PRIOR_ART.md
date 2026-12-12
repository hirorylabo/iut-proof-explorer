# Prior Art Outside This Repository

This file maps work **outside** IUT Proof Explorer that overlaps each open problem, so that no agent session re-proves something that already exists elsewhere, and so that we reuse it lawfully when we can. It complements `RESEARCH.md` §3, which surveys `lana-agents/iut` itself.

The December 2 survey covered 30 repositories. The December 4 survey added 32, including 13 dependencies already pinned here. Eleven of those dependencies were checked through their license and toolchain files, and the LANA interim report through its published PDF. The December 5 search indexed two sources and three previously screened or lower-priority matches. The December 12 P8 search added a comparison in fixed coordinates. [Registry](prior-art/registry.tsv) · [Decisions and outstanding reviews](prior-art/reviews.md)

Nothing in this file is a claim that the cited works are correct. Paper results are listed as "paper", Lean results as "Lean", with the model they live in.

## 1. Before starting a proof

Choose a question in §3. These three commands work from the repository root with Git and Python 3, including before installing Lean. Replace `P8` with any of `P1`–`P7` or a stage such as `STAGE4`. `P8` and `IND2` select the same sources.

```sh
./scripts/prior_art_check.sh --topic P8 --list       # offline: surveyed sources, licenses and local Lake pins
./scripts/prior_art_check.sh --topic P8 --review     # compare public heads with the reviewed revisions
./scripts/prior_art_check.sh --topic P8 --discover   # look beyond the registry, including forks
```

**Find work in progress.** The branch check covers each registered branch. Inspect upstream's open PRs, issues, branches and multiradial roadmap as well. Search for a term from the target's hypotheses. For instance, `--discover 'IUT "Corollary 3.12"'` searches public names, descriptions and READMEs and shows unregistered candidates from the first 30 results, sorted by recent activity. Search code separately for a declaration name. Readers using only a browser can use the same searches. [Active PRs](https://github.com/lana-agents/iut/pulls) · [Issues](https://github.com/lana-agents/iut/issues) · [Branches](https://github.com/lana-agents/iut/branches) · [MR roadmap](Iut/Multiradial/ROADMAP.md) · [Repository search](https://github.com/search?q=IUT+%22Corollary+3.12%22+in%3Aname%2Cdescription%2Creadme+is%3Apublic+fork%3Atrue&type=repositories&s=updated&o=desc) · [Lean code search for Cor312VariantHolds](https://github.com/search?q=Cor312VariantHolds+language%3ALean&type=code)

**Read an update.** Each `MOVED` row links the exact reviewed and observed commits. `--review` shows the direction of history, sample changed paths and an independent comparison of any focus files for the topic. A matching blob means that file's bytes match. Imports, hypotheses in other files and new results elsewhere still need inspection. A three-dot diff after a history rewrite starts at the merge base. When GitHub returns 300 files or the histories diverge, use a checkout of the external repository containing both commits and run `git diff --name-status OLD_SHA NEW_SHA`, then `git diff OLD_SHA NEW_SHA -- path/to/file`. [Focus files](prior-art/focus.tsv) · [GitHub comparison limits](https://docs.github.com/en/rest/commits/commits#compare-two-commits)

**Record a reuse decision.** Link the source at a full SHA or DOI, name the declaration, state its hypotheses alongside the local target and say which step remains. If the existing dependency supplies the result, import that module. If the types differ, isolate the smallest comparison lemma. Apply the license and attribution policy in §2 before a port. A citation, an example or a reason to set work aside is also a contribution. For a new candidate, add its branch, reviewed SHA/date, license, toolchain, reuse mode and topics to the registry and a sentence in §3. Add stable file paths when they will help a future reader. [Worked decisions](prior-art/reviews.md)

Only advance a row's `checked_sha` and `checked_date` after reviewing the changes for **all its registered topics** and recording the disposition. A partial review records its two SHAs and remaining work in the review log. Lake pins change only with a separately verified dependency update. The check reads public data and the local manifest. For a quick head comparison omit `--review`. Add `--include-skip` to revisit set-aside entries. Exit 2 indicates an incomplete lookup or input error. A complete check exits 0, or 1 with `--strict` when a branch moved.

In a release that uses an external result, credit its author, link their declaration at the reviewed SHA or their paper's DOI, and link the local comparison at the release tag. The living index serves contributors looking for subsequent work.

| Approach | Where it helps here | Limit to account for |
|---|---|---|
| Follow an upstream Release | Cite a version chosen by its authors and distribute a reproducible entry point. [GitHub Releases](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases) | Work can land on a branch or an open PR before the next tag. |
| Pin a dependency, or a Git submodule when its files must be shipped | Record the exact source used by a build. For a Lean package already present, check the Lake pin first. [Git submodules](https://git-scm.com/book/en/v2/Git-Tools-Submodules) | A pin identifies code. The contributor still has to match the theorem's domain and hypotheses. |
| Compare registered branches and search public forks by topic | Track untagged progress and find work such as the separate finite-cover development in the review log. [Searching forks](https://docs.github.com/en/search-github/searching-on-github/searching-in-forks) | Each candidate needs a source review. Keywords and GitHub's returned file list have limited coverage. |

## 2. Reuse policy

What you may bring in depends on the license and the Lean toolchain of the source. This repository pins `leanprover/lean4:v4.32.0` and Mathlib `v4.32.0` and is licensed Apache-2.0.

| Source | How to reuse | Obligations |
| --- | --- | --- |
| Apache-2.0 or MIT, same toolchain (`v4.32.0`) | `require` it in `lakefile.toml` at a pinned rev, or port the declarations | Keep the source's copyright notice; record the source repository and SHA in the module docstring |
| Apache-2.0 or MIT, other toolchain | Port: restate and re-prove in this repository, adapting to Mathlib `v4.32.0` | Keep the original copyright line in the ported file's header, add a "Modified from <repo>@<sha>" line (Apache-2.0 §4(b)); for MIT, include the MIT permission notice |
| CC BY 4.0 (some paper folders, e.g. `turahigashi/.../ind2-gap`, `.../log-shell-edge`) | Port with attribution | Credit the author and DOI, link the license, say what changed |
| GPL-3.0 (`adamrsophie/IUTLean`) | **Do not copy code into this repository.** Read and cite. To contribute to it, contribute there under its license | Cite by URL and SHA |
| No license file | **Cite only.** The default is all rights reserved | Cite by URL and SHA |
| Paper-only result (any license) | Restate the statement as a Lean target and write the proof fresh | Cite the paper (DOI) in the module docstring |

Copyright headers: files derived from `lana-agents/iut` keep their LANA Project header. New files written here should carry the contributor's own copyright line, not "LANA Project".

## 3. Prior art by problem

Choose a row to see the external statements, hypotheses and local question. The formal targets are in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md).

| Topic | Sources and outstanding comparison |
|---|---|
| [P1 · Packet shell excess](#p1) · [P2 · Packet index](#p2) | Trace duality and lattice bases in the pinned p-adic library |
| [P3 · Wild places and 2](#p3) · [P4 · Archimedean defect](#p4) | Local logarithms, small-place bounds and Mathlib volumes |
| [P5 · Containers](#p5) · [P6 · Literal and variant statements](#p6) | Countermodels and split-prime results on explicitly named types |
| [P7 · Growth with ℓ](#p7) | Explicit estimates, assumptions on the prime and fixed-ℓ numerical examples |
| [P8 · Faithfulness of (Ind2)](#p8) | Unit scalars, finite-index norm groups and the open comparison with the log-shell |
| [Stages 3–5](#stages) | Work packages, anabelian inputs and numerical consequences |

<a id="p8"></a>

### (Ind2) faithfulness of `tensorAut` (research priority 1; open part is Problem 8)

- **Already available for part (c).** The pinned local class field theory library supplies `PadicField.existence` on finite-index subgroups of the **multiplicative group** `Kˣ`. Use it for the norm-group step. The remaining work includes relating those subgroups to the source lattice and transporting its action to the additive log-shell. [Pinned declaration](https://github.com/lana-agents/local-class-field-theory/blob/a6655a871f92138e486362f08f7df48204f3e985/LocalClassFieldTheory/Reciprocity/ExistenceTheorem.lean#L277-L283) · [Local Lean check](prior-art/reviews.md#p8-check)

- **Minamide–Tsujimura.** In the setting of Definition 7.3, Theorem 7.4 (Theorem F) proves that the natural injection `ℤ_p^× → Ism(G_K)` is bijective under the stated hypothesis on the residue Galois group. Remark 7.3.1 relates their lattice to IUT II, Example 1.8(iv), for a finite residue field. This is the source of the scalar identification. [RIMS-1973, §7](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1973.pdf#page=59)
- **Fixed coordinates, reviewed 2026-12-12.** [`MochizukiABC.fixedIsmPacket_eq` and `fixedIsmReading_eq`](prior-art/reviews.md#p8-fixed-ism) address a closely related question for nonzero multipliers and a fixed realization. Compare the individual factor equivalences before using this for [P8(c)](OPEN_PROBLEMS.md#p8).
- **This repository** (`Iut/WallEquiv/Ind2Fidelity.lean`, 2026-12-02): a factor automorphism in `factorAut` that stabilizes every open `ℤ_p`-submodule of the log-shell is a `ℤ_p`-scalar (`exists_eq_smul_of_openStable`), and the tier of such maps has gap `0` (`gapOpenStable_eq_zero`, `gapOpenStable_lt_gap`). This is the Lean side of "(Ind2) alone gives no gap"; `Ism(G_K) = ℤ_p^×` itself is Minamide–Tsujimura's theorem, and the formal bridge from `Ism` to `OpenStable` is Problem 8 (c).
- **turahigashi/iut-explicit-initial-theta** (Apache-2.0; these folders CC BY 4.0):
  - `ind2-gap/` (paper, Zenodo 10.5281/zenodo.24039377): closed form of the (Ind2)-terms of `lana-agents/iut` and `Δ(D) > 0` on LANA's definitions. Already credited and formalized here in `Iut/WallEquiv/Ind2Orbit.lean`.
  - `three-tiers/` (paper, 10.5281/zenodo.24043000): at small places (p odd, `e ≤ p − 2`) the hull reached by the IUT IV Prop. 1.2 automorphisms and by factorwise log-shell automorphisms is exactly `p^(⌈λ⌉ − 𝔡_I)·(R_I)^∼`; the Step (v) container is `p^(⌊λ⌋ − 𝔡_I)·(R_I)^∼`.
  - `log-shell-edge/` (paper v1.2.0, 10.5281/zenodo.24572663; Lean `v4.30.0` with cited results as hypotheses): automorphisms of `G_K` that are not field automorphisms move `𝒪_K` to the edge of the log-shell. Its Thm 7.1 claims that when every factor is small (p odd) the actual (Ind1) and (Ind2) together reach the hull `p^(⌈λ⌉ − 𝔡_I)·(R_I)^∼`, the same hull as maps that preserve each factor's log-shell (three-tiers Thm 3.2), which is the class `tensorAut` models.
  - **What needs comparing in Lean.** The unit-scalar tier has gap zero and the enlarged `tensorAut` tier has positive gap on the definitions in this repository. Urahigashi's proposed role for the (Ind1) maps `α_+` leads to a concrete test at small places. Problem 8(a) asks whether the tensor products of the source actions and the enlarged family reach the same hull. Part (c) asks for the separate `Ism` to `OpenStable` comparison. [Problem 8](OPEN_PROBLEMS.md#problem-8-an-ind1-faithful-tier-and-the-formal-bridge-from-ism)
- **tommac/cor312-obstruction-lean** (code MIT, Lean `v4.35.0`, no Mathlib): `Indeterminacy.lean` models arbitrary finite compositions of (Ind1), (Ind2), (Ind3) on an abstract ordered ring. A toy model, not LANA's types.
- **manchichi777-ux/iut-cor312-template-bounds** (paper v1.0, 2026-11-17; pseudonymous, AI-assisted, not refereed, not formally verified by its own account; no license: cite only): Prop. 3.3 proves `Ism(G_k) = ℤ_p^×·id` for the standard realization through the logarithm, by a trace argument over the finite layers, and Prop. 4.5 computes the hull when the finite-place (Ind2) action is enlarged to factorwise lattice automorphisms, the same enlargement as `tensorAut`. Its §7.4, question 5, leaves open whether that realization is the one IUT III uses. This is an independent paper route to Problem 8 (c). [Template bounds paper repository](https://github.com/manchichi777-ux/iut-cor312-template-bounds/tree/a274eb4c6c7335de00f225bf484b8e39d2d8482e)
- **adamrsophie/IUTLean** at `8ea46a2` (GPL-3.0: cite only; Lean `v4.36.0`): `IUT/PaperII/IsmWildLevel.lean` proves a scalar criterion (`ismWild_scalar_of_preimage`: an `R`-linear endomorphism of `R^d` that preserves every `ψ⁻¹(I n)` is a scalar) and a trace-image lemma, the Lean half of the argument of Prop. 3.3 above; the field-theoretic identifications are argued on paper only. `IUT/PaperIII/Corollary312/IsmOrbitHull.lean`, a model test on `K = ℚ_p(√2)` by its own description, computes that factorwise diagonal maps inflate the log-volume by `N log p / 2` while scalars inflate it by `0`. That is the contrast between `gap_pos` and `gapFieldUnit_eq_zero` here, in a coordinate model, not on LANA's types. [Scalar criterion](https://github.com/adamrsophie/IUTLean/blob/8ea46a2f99687b293a1e80ca6dd57c84f0483a26/IUT/PaperII/IsmWildLevel.lean)
- **AnabLab/kb** (content CC BY 4.0, scripts Apache-2.0; paper only; entries on `main` are reviewed for labelling, which the README says does not make them true): theorem entries on how automorphisms of `G_{ℚ_p}` that are not field automorphisms act on units, for example `automorphisms-of-the-galois-group-of-qp-scale-norm-one-units` (odd `p`: the norm-one units of `ℚ_{p²}` are raised to a power `b ∈ ℤ_p^×`) and `automorphisms-of-g-q3-scale-the-lines-of-q9-and-q3-sqrt3-independently`. These are concrete (Ind1) actions of the kind Problem 8 (a) needs; a port must credit the entries under CC BY 4.0. [AnabLab entries](https://github.com/AnabLab/kb/tree/c6bfdacf33679ba9eb5b78b72118aed6186b98ee)
- **Dupuy–Hilado**, "The Statement of Mochizuki's Corollary 3.12: Initial Theta Data" (arXiv:2004.13228; Ramanujan J. 68, 2025) and "... the First Two Indeterminacies" (preprint): the published human-readable reference for (Ind1) and (Ind2).
- Toshihisa Urahigashi posted the written gap calculation and clarified which automorphism family it uses. The follow-up asks where a proposed profile switch enters the argument. These are reports by their author. [Upstream issue #2](https://github.com/lana-agents/iut/issues/2) · [Upstream issue #4](https://github.com/lana-agents/iut/issues/4)

<a id="p1"></a>

### Problem 1: `ShellExcessAdditive`

- `lana-agents/padic-log-volume` (Apache-2.0, `v4.32.0`, already a dependency): `TraceDuality.lean` has traces, integral lattices and trace-dual bases in tensor products of finite `ℚ_p`-algebras, the ingredients of IUT IV Prop. 1.1. Use these instead of re-building lattice bases.
- `LANA-Project/iut4-sec1` (merged upstream): IUT IV Prop. 1.4(iii) error bound.
- `turahigashi/.../three-tiers/` (paper): exact hull at small places, see above.
- **Still new here:** the general Haar-modulus additivity of `⊗_j g_j`. No external Lean proof was found.

<a id="p2"></a>

### Problem 2: `PacketIndexFormulaGalois`

- `lana-agents/padic-log-volume` `TraceDuality.lean` (dependency) for discriminants and trace duals in tensor products.
- `turahigashi/.../three-tiers/` uses the exact different exponent `𝔡_I` of the packet (paper).
- **Still new here:** the exact Galois-packet formula in Lean. No external Lean proof was found.

<a id="p3"></a>

### Problem 3: `κ` at wild places and at `p = 2`

- `lana-agents/padic-log-volume` `PadicLog.lean` (dependency): `padicLog` on principal units, its image ball, and uniform norm bounds. Build on these.
- `turahigashi/.../log-shell-edge/` (paper + partial Lean `v4.30.0`, CC BY 4.0): exact `ℤ_p`-span of the images of `𝔪_K^m` (it is `𝔪_K^{lo(m)}`), **only for p odd and `e ≤ p − 2`**. Its lattice lemmas may port, but they do not cover the open cases.
- The December 4 survey records an explicit presentation of the Galois group at 2. The value of `κ` at wild places and at 2 remains a separate local-logarithm question. [roed-math/gq2-lean](https://github.com/roed-math/gq2-lean/tree/3c7b1abaf04ec8424decc2b1eb1b91bfe0ce5a33)

<a id="p4"></a>

### Problem 4: exact archimedean hull defect

- The 2026-12-02 survey identified Mathlib's Euclidean ball volume results. An existing proof of this specific defect formula would be a useful pointer.

<a id="p5"></a>

### Problem 5: multi-container constraints without `ThetaShift`

Several projects prove "the cited results do not force the wall" in their own models. None uses LANA's `EtaAlg` / `MultiContainer` types, so the Problem 5 question itself is still open, but check these first because a countermodel there may transfer:

- `turahigashi/.../profile-independence/` (paper + Lean `v4.30.0`, Apache-2.0): a profile-level countermodel showing the value-group profile switch is independent of the other assembly inputs (at `ℓ = 7`; aggregate scale `12/(ℓ(ℓ+1))` for odd `ℓ ≥ 5`). Closest in spirit to sub-question (a).
- `turahigashi/.../where-311-sits/` (paper + Lean `v4.30.0`, 224 Lean files, Apache-2.0): the 22 results the proof of Cor. 3.12 uses, stated as hypotheses about log-volumes; models (one from actual local objects over a finite extension of `ℚ_p`) where the conclusion fails; two strong readings of (SHE) and LANA's equality (9-1) each imply it.
- `turahigashi/.../cor312-assembly/` and `reading-family/` (paper + Lean): conditional assembly Thm 3.11 ⇒ Cor 3.12, and 36 readings of Cor. 3.12 that all yield the same height inequality.
- `tommac/cor312-obstruction-lean` (code MIT, `v4.35.0`): the Step (xi) scale-conservation dichotomy (`scholze_stix_step_xi_dichotomy`, `no_consistent_scale_for_szpiro`) over any linearly ordered commutative ring.
- `lana-agents/iut` `Iut/WallEquiv/NonDerivable.lean` (already in this repository): Step (xi) is not derivable from the formalized Theorem 3.11.
- `DrAbx123/...` (Apache-2.0, `v4.32.2`): source-oriented IUT I–IV; its Step XI contract is open. `Takkun-kohinata/IUT_LEAN`, `MoheetBrain/iut-bridge-audit`, `Luminescence10086/...` (no license; cite only) contain related wall and bridge audits.

<a id="p6"></a>

### Problem 6: `Cor312LiteralHolds` vs `Cor312VariantHolds`

- The MIT code of `tommac/cor312-obstruction-lean` uses an ordered-ring model on Lean `v4.35.0`. Its split-prime results include `split_place_ind1_hull_eq_min` (the union over two conjugate places is the ball of `j²·min(a₁, a₂)`), `split_sum_eq_two_min_iff_eq` (the uniformity criterion `a₁ + a₂ = 2·min(a₁, a₂) ↔ a₁ = a₂`) and `cor312Literal_not_implies_cor312Variant` on the curves `E_m / ℚ(i)`. [Pinned LanaBridge module](https://github.com/tommac/cor312-obstruction-lean/blob/cf5b70c63b587f46ad32b58bd20e28ea4bf2906c/anc/lean/Cor312Obstruction/LanaBridge.lean)
- `turahigashi/...` first and fourth reports (paper): explicit initial Θ-data with mixed reduction at a split prime; `initial-theta-catalogue/` and `fourteen-levels/` give concrete data (7 and 14 initial Θ-data) usable as test instances; `reading-family/` covers the (Ind1) axis in a Lean component model.
- **Still new here:** both statements on LANA's genuine declarations (`rhsDataLit.rhs` vs `rhsData.rhs`). Recommended route: port the statements of tommac's three lemmas to `InitialThetaData` and use turahigashi's explicit data for the strict-separation instance.

<a id="p7"></a>

### Problem 7: `ℓ`-growth sensitivity of Theorem 1.10

- `yygotm/expest-section5-lean` (MIT, **`v4.32.0`, same toolchain**): two independent Lean formalizations (Claude and GPT) of the numerical argument of §5 of *Explicit estimates in IUT* (Mochizuki–Fesenko–Hoshi–Minamide–Porowski, Kodai Math. J. 45, 2022) through Corollary 5.8, with Theorem 5.1 **assumed**. At large height it selects a prime `ℓ` satisfying (P1)–(P3) outside an explicitly bounded excluded set, from an explicit prime-number-theorem bound. That is the machinery Problem 7 needs.
- `lana-agents/iut` Issue #1 (`jacobalansussman`, gist `SzpiroFromVariant.lean`, license unknown: cite only).
- `turahigashi/...` fifth report and `bridge-and-size/` (paper): the two constants and the size of the bridge.
- `lana-agents/prime-counting` (Apache-2.0, `v4.32.0`, not required by `iut`): a scaffold with no declarations. Its README says the printed IUT IV Prop. 1.6 bound `π(x) ≤ 4x / (3 log x)` remains open in the `lana-agents` repositories (`iut` uses the factor `3/2` instead) and names `PrimeNumberTheoremAnd` as the way to close it.
- `laichunwing/IUT-Verification` (no license: cite only; SageMath, not Lean): 26 exact-arithmetic checks of the numerics of IUT IV Theorem 1.10 and of the local data of `11a1` at `p = 11`, including propositions of turahigashi's fifth report.
- `TauCetiProject/TauCeti` (Apache-2.0, `v4.37.0-rc1`): `TauCeti.AbcConjecture`, its equivalence with `ABC.abc` of `formal-conjectures`, and Szpiro's conjecture implying abc with exponent `3/2` through the Frey curve. Useful for matching LANA's ABC target statement to the community statement.
- The separate Python examples at fixed `ℓ = 13` give test inputs for an independent calculation. The uniform bound in P7 remains open. [ABC equivalences](https://github.com/TauCetiProject/TauCeti/blob/4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc/TauCeti/NumberTheory/AbcConjecture.lean) · [SageMath checks](https://github.com/laichunwing/IUT-Verification/tree/31456480bce5b11b40e682c676625f4d41397ddd) · [Fixed-prime example](https://github.com/laichunwing/IUT-III-Corollary-312-Database/blob/2395240e86c15d44ad35ea9d810aff1cd8d850d8/p1_11a1.txt)

<a id="stages"></a>

### Stages 3–5 of Mochizuki's 2026-04 formalization plan

- NYLL and its AnabelianGeometry distribution share modules. DrAbx123 also develops finite-cover recovery on semi-graphs in Lean 4.30. [Source comparisons and declarations](prior-art/reviews.md)

- Whole plan up to IUT III Theorem 3.11: `adamtopaz/iut_plan` (no license: cite only; no Lean): Adam Topaz's plan in 31 work packages and 42 source cards. Corollary 3.12 and IUT IV are outside its scope. [IUT plan](https://github.com/adamtopaz/iut_plan/tree/396183e44b58ebc6d44de368685da9610756ab70)
- Stage 5 (numerical aspects): `yygotm/expest-section5-lean` above. `bblnt/IUT-Effective-Bounds` (Python; the README says MIT but there is no license file: cite only) evaluates the same Kodai 2022 bounds numerically.
- Stage 4 (earlier anabelian results): `n-yamaguchi-0729/AnabelianGeometry` (Apache-2.0, `v4.36.0`; genus-zero weak reconstruction), `dagurtomas/AnabelianAlgorithms` and `AnabelianLib` (Apache-2.0; Neukirch–Uchida and Hom-form examples whose theorem boundaries are isolated as `axiom`s, so a port must turn them into explicit hypotheses to pass `audit_trust.sh`), `laundrevity/anabelian` (no license; cite only). None is on `v4.32.0`, so reuse means porting.
- Stage 4, added 2026-12-04: `lana-agents/padic-hodge` (Ax–Sen–Tate, Tate's theorem and Hodge–Tate representations, aimed at the relative p-adic Grothendieck conjecture, [LocAn] Theorem A, for IUT III Theorem 3.11), `lana-agents/cm-globalization`, `configuration-spaces` and `generalized-albanese` (all Apache-2.0, `v4.32.0`, not required by `iut`); `adamtopaz/otriangle` (no license: cite only; `v4.32.0`; Hoshi's *Introduction to mono-anabelian geometry* with a Verso blueprint, local class field theory left as two `sorry`); `n-yamaguchi-0729/NYLL` (Apache-2.0, `v4.36.0`; the umbrella library of which `AnabelianGeometry` is one distribution, all code written by Codex by its README); `AnabLab/kb` (above); and the `FilteredLocalGaloisGroups` and `AnabelianGeometryAndNonabelianChabauty` roadmaps of `TauCetiProject/TauCetiRoadmap`.

## 4. Proposed new problems from this survey

These are proposals for `OPEN_PROBLEMS.md`, to be promoted after review. They are lettered, not numbered: a problem gets the next free number in `OPEN_PROBLEMS.md` only when it is promoted, so these letters never collide with problems added there in the meantime.

1. **Proposal A: bridge to the explicit estimates.** Add `yygotm/expest-section5-lean` as a pinned dependency and state precisely how LANA's `Iut.Theorem110Invariants.theorem110` output relates to the Theorem 5.1 hypothesis assumed there: prove the implication, or isolate the exact mismatch (constants, `ℓ` range, the field `F`). This connects the LANA trunk to Stage 5.
2. **Proposal B: tommac's split-prime separation on genuine data.** Port the statements of `split_place_ind1_hull_eq_min`, `split_sum_eq_two_min_iff_eq` and `cor312Literal_not_implies_cor312Variant` from tommac's ordered-ring model to LANA's `InitialThetaData`. This is a concrete route into Problem 6.
3. **Proposal C: Lean statement of the small-place hull.** State turahigashi's three-tiers hull `p^(⌈λ⌉ − 𝔡_I)·(R_I)^∼` and log-shell-edge Thm 7.1 against LANA's `logShell` / `leastHull`, as explicit hypotheses first, then prove what can be proved. This is the hypothesis-first version of Problem 8 (a); promote it as a sub-task of Problem 8 rather than as a new problem.

## 5. Repositories surveyed and set aside

`wyx66624/ABCConjecture`, `aniimura/ABC`, `Shinsuke-Hamaji/acb-proof-lean4-for-iut`, `CharlesCNorton/iut-verified` (Rocq), `PriestAmbrose/IUT-Corollary3_12-Lean`, `com-junkawasaki/iut-lean`, `zyh20041227/abc-iut-formal-audit` and `EpsilonIUTT/ProjectEpsilon` were recorded as `skip` for this survey. The registry gives the revision, license and toolchain for each. For example, the CharlesCNorton entry uses Rocq and the PriestAmbrose entry pins Lean 4.28.0. A pointer to a matching declaration at a newer revision is welcome. `aniimura/ABC`, `Shinsuke-Hamaji/acb-proof-lean4-for-iut` and `CharlesCNorton/iut-verified` have no README, nor does `Takkun-kohinata/IUT_LEAN`, which stays in §3 because of its `SORRY_LEDGER.md`. `Ember-Institute/KirtiJoshi-abc` follows Kirti Joshi's arithmetic Teichmüller route, has no license, and its README says the project is paused indefinitely (commits continue); it is watched, not reused. `tdupu/iut` is a GitHub fork of `lana-agents/iut` with no commits of its own. All of them stay in the registry so the freshness check still covers them (`--include-skip`).

## 6. December 4 survey incorporated from the parallel branch

Commit `48b85af9515975faedd4aef2aa8694397ee76246` supplied the 32 additional rows and their original review dates. Thirteen are `lana-agents` packages already in the manifest, including Tate curves, heights, fundamental groups and local class field theory. In particular, the manifest uses `lana-agents/genl`. Its upstream `LANA-Project/genl` has a separate citation row. The offline listing matches pins by repository URL. [Registry](prior-art/registry.tsv) · [Lake manifest](lake-manifest.json)

- **Pinned dependencies.** Thirteen `lana-agents` repositories that `lake-manifest.json` already pins are now rows with `base = lana-dependency`, so the freshness check covers them: `tate-curves-theta`, `orbicurve-cores`, `belyi`, `heights`, `pi1`, `oka`, `formal-schemes`, `continuous-kummer-theory`, `local-class-field-theory`, `weil-curves`, `elliptic-curves`, `curves-jacobian` and `genl`. Their `checked_sha` is the branch head, not the pin. `lana-agents/genl` is the fork the manifest uses; `LANA-Project/genl` stays as its upstream.
- **Not required, not yet started.** `lana-agents/elliptic-reduction` and `lana-agents/conjugacy-separability` are scaffolds with no declarations; `iut` no longer needs the first (its README).
- **Watched or cited.** `katobungen/LANA_report_202607` (source of the LANA Project's July 2026 interim report, which says the Lean code was not published with it); `competemath/tengoku` (an aggregate that carries `lana-agents/iut` and ten other LANA libraries on `v4.34.0-rc2`); `sfingali/joshi-abc-formalization` (Joshi's route, like `Ember-Institute/KirtiJoshi-abc`).
- **Screened outside the December 4 registry.** Lean repositories on abc that do not use IUT: `b-mehta/ABC-Exceptions`, `seewoo5/lean-poly-abc`, `conao3/lean-abcbound`, `ryzfsu/abc-log-bound-two-ninths` and `-subexponential`, `alexlegeartis/RudinConjecture`, `veljjanoski/erdos393-palomar`, `LakovskyR/brocard-abc`, `Wrnsk/hall-conjecture`, `Aky-lab/abc-exceptional-set-11-20`. Repositories whose IUT content is a name, a metaphor, a reading guide or a single reformulation: `thelegend237/IUT-Lean`, `Takeo140/computational-core`, `oneman/motizukipdf`, `bottlenome/onepagers`, `TalaatHarb/abc`, `telleroutlook/abc-conjecture-verification`, `math-fournity/iut-corpus-audit`, `Sumuji-zkdwn/primitive-lean`, `JamesShakarji/Inter-Universal-Teichmuller-theory`.
