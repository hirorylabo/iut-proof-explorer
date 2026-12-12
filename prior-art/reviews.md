# Decisions on external IUT work

Use this log to hand a contributor a specific source, the question it answers and the next comparison. Record the reviewed range and which topics it covers. A finding about one file can be recorded while the broader repository review stays open. [Topic index and review commands](../PRIOR_ART.md) · [Registered revisions](registry.tsv)

## 2026-12-12

<a id="p8-fixed-ism"></a>

### P8(c) · Fixed coordinates and induced factor automorphisms

The P8 search found [adrianvalentim/Mochizuki-ABC-formalization at `0cf5c74`](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/tree/0cf5c74abc0b2b83319e61f7ce75912fd0d48387). Its main Lean project uses Lean 4.32.0 and a [vendored `iut`](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/blob/0cf5c74abc0b2b83319e61f7ce75912fd0d48387/lean/lake-manifest.json). This is a reading of declarations. We have not built that checkout.

| External declaration | What it compares | Remaining local question |
|---|---|---|
| [`MochizukiABC.ism_preserves_open_lattice`](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/blob/0cf5c74abc0b2b83319e61f7ce75912fd0d48387/lean/MochizukiABC/IsmNormLattice.lean#L221-L224) | With the file's local field and ambient algebra hypotheses, `β ∈ Ism p Ω K` preserves the embedded image of an open bounded additive subgroup of `K`. | Compare the ambient field and embedding to `IsmAt` and `iota`. The local map must be induced by the specified `ι`. |
| [`fixedIsmFactor_eq` and `fixedIsmPacket_eq`](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/blob/0cf5c74abc0b2b83319e61f7ce75912fd0d48387/lean/MochizukiABC/FixedIsmPacket.lean#L22-L66) | A nonzero multiplier gives equality of the pooled factor set with the scaled shell. The packet result assumes nonzero multipliers at every factor. | Construct an individual `ℚ_p`-linear equivalence for each `ι` and verify `InducedBy`, `factorAut` and `OpenStable` in [our definition](../Iut/WallEquiv/IsmStatements.lean#L113-L132). |
| [`fixedIsmReading_eq`](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/blob/0cf5c74abc0b2b83319e61f7ce75912fd0d48387/lean/MochizukiABC/FixedIsmPacket.lean#L131-L177) | For `D` and `U : MarkedUnitChoices D`, the signed reading is `D.rhsData.rhs - gap D`. | A direct comparison with `gapWith D (ismAutFamily D.Kt)` is still required. |

**Decision.** Cite these results and compare types first. No external code was copied. The [project’s license section](https://github.com/adrianvalentim/Mochizuki-ABC-formalization/tree/0cf5c74abc0b2b83319e61f7ce75912fd0d48387#contributing--license) distinguishes its own code from vendored libraries.

### Scope of the branch check

Before adding that source, `./scripts/prior_art_check.sh --topic P8 --review` reached all nine registered branches. Six matched, three moved. [Upstream](https://github.com/lana-agents/iut/compare/b4a9966ffe09b5019b57e05b2497972b22799e4a...88ba672ae535c4070830e31bbb183cf6dc69a45b) added a CI change after the December 7 review. The `IndAut.lean` blob still matches. [tdupu/iut](https://github.com/tdupu/iut/compare/553076af459e7a401bfee63a4607814d1c854477...a6f2bedbcec772a606d3d902039cd6e7cba76b15) reached the same `a6f2bed` reviewed below for upstream, from a different baseline. Its wider `PrimeStrip` changes remain to be compared. `adamrsophie/IUTLean` is still at the previously compared `7d3b550`. No multi-topic baseline or dependency pin changed.

## 2026-12-07

`./scripts/prior_art_check.sh --topic P8 --review` reported two moved branches. Both reviews below cover P8 only, so neither registry row advances. `--topic P8 --discover` returned two unregistered matches, both genetic-algorithm repositories unrelated to IUT.

<a id="p8-iutlean-ism"></a>

### P8(c) · IUTLean's `Ism` rigidity takes linearity and class field theory as inputs

`adamrsophie/IUTLean` (GPL-3.0, Lean 4.36.0) moved from `8ea46a2f99687b293a1e80ca6dd57c84f0483a26` to `7d3b55028dcc8537999dc4fcd223561b1008d1c9`. Commits `ea04c78` and `47046b4` (2026-12-05) added `IUT/PaperII/IsmRigidity.lean` and `IUT/PaperII/IsmNormTrace.lean` and changed `IUT/PaperII/IsmFiniteLevel.lean`. These files were read for comparison. No code was copied, as required for GPL sources by `PRIOR_ART.md` §2. [Compared commits](https://github.com/adamrsophie/IUTLean/compare/8ea46a2f99687b293a1e80ca6dd57c84f0483a26...7d3b55028dcc8537999dc4fcd223561b1008d1c9)

| IUTLean at `7d3b550` | This repository |
|---|---|
| `ismFiniteLevel` is a subgroup of `E ≃ₗ[ℤ_[p]] E`. `ℤ_p`-linearity is part of the definition, and its docstring calls it the reading of continuity. | Upstream `Multiradial.PrimeStrip.Ism` consists of multiplicative automorphisms of `O^{×μ}` without continuity. Step 3 derives the `ℚ_p`-linearity of `ismLogEquiv ι` on each finite `K` (`IsmLinear.ismLogEquiv_smul`). |
| The lattice form of the local existence theorem is a named hypothesis: `ismRigidClassFieldClaim`, or `ismTraceNormClaim` in `IsmNormTrace`. | `PadicField.existence` from the pinned LANA library makes this step unconditional (`IsmNorm.map_eq_of_relIndex_ne_zero`, `IsmLog.ismLogEquiv_mem_of_le`). |
| `ismRigid_scalar` and `ismRigid_level_scalar` prove that a `ℤ_p`-linear map preserving every open submodule is a `ℤ_p`-scalar, without hypotheses. | The same linear algebra is `Ind2Fidelity.exists_eq_smul_of_openStable` (Phase 5, 2026-12-02), on `LocalConstruct.Factor`. |
| The commit message says the transport to IUT III, Proposition 1.2 (vi) and (Ind2) is open. | Step 4 (`IsmStatements.IsmFactorStatement`) and `GapIsmStatement` state this transport on upstream's `Factor` and `gapWith`. Both are still open. |

**Decision: cite, do not port.** The two developments use different models of `Ism`, and the license rules out reuse of the code. The general lemma used for step 3 (`PadicSmul.map_smul_of_continuous_padic`) has no counterpart there, because linearity is assumed there. **Open review.** The other registered topics of this row, IND2 outside `Ism`, P5 and P6, are not covered. They concern the 70 other changed paths, including `IUT/PaperIII/Corollary312/IsmScalarOrbit.lean` and `Ind2TensorTransport.lean`. The row keeps `8ea46a2`.

### Upstream `lana-agents/iut` · No change for P8

`lana-agents/iut` moved from `b4a9966ffe09b5019b57e05b2497972b22799e4a` to `a6f2bedbcec772a606d3d902039cd6e7cba76b15`, three commits on MR9 (`Thm19/CvLine.lean`, `Thm19/NFModelLine.lean`, `Thm19/KappaCoric.lean`, `Uchida/KappaCoric.lean`, `Cusp/RouteBTate.lean`, `HodgeTheater/DStarConj.lean`). None of them changes `Ism`, `Reconstruction/Local/LogShellGalois.lean` or `Concrete/LocalConstruct`, so P8(c) does not depend on them. The row covers all topics and keeps `b4a9966` until the whole range is reviewed. [Compared commits](https://github.com/lana-agents/iut/compare/b4a9966ffe09b5019b57e05b2497972b22799e4a...a6f2bedbcec772a606d3d902039cd6e7cba76b15)

## 2026-12-05

A public branch check including set-aside entries reached all 67 repositories. Sixty-four heads matched their recorded revisions. The three moved branches are documented below. After classifying the search results, repeating the same public query returned 19 matches and zero unregistered candidates within that query.

<a id="p8-check"></a>

### P8(c) · Reuse the local class field theory existence theorem

The Lake manifest already pins `lana-agents/local-class-field-theory` at `a6655a871f92138e486362f08f7df48204f3e985`. With a prime `p`, a finite extension `K/ℚₚ` and an algebraically closed ambient field with compatible algebra structures, `PadicField.existence` represents a subgroup `N : Subgroup Kˣ` of nonzero index as the norm group of a finite abelian extension. [Source declaration](https://github.com/lana-agents/local-class-field-theory/blob/a6655a871f92138e486362f08f7df48204f3e985/LocalClassFieldTheory/Reciprocity/ExistenceTheorem.lean#L277-L283)

In P8(c), `latticeH` is the image of fixed units in a quotient. `Ism` preserves those lattices as the open Galois subgroup varies. A contributor can now focus on how a finite-index subgroup of `latticeH p K ⊤` is realized in terms of these norm groups and how the action transports through the logarithm to `OpenStable`. [Source lattice and action](../Iut/Multiradial/PrimeStrip/Kummer.lean) · [Local stability condition](../Iut/WallEquiv/Ind2Fidelity.lean) · [Problem 8](../OPEN_PROBLEMS.md#problem-8-an-ind1-faithful-tier-and-the-formal-bridge-from-ism)

This check ran on the repository's pinned Lean 4.32.0 with its dependencies built. The output for `#print axioms` was `[propext, Classical.choice, Quot.sound]`. `Iut/WallEquiv/IsmNorm.lean` now uses `PadicField.existence` and `PadicField.exists_abFin_normGroup_le_pow'` for the first half of P8(c), and `Iut/WallEquiv/IsmLog.lean` builds on it for steps 1 and 2 of the `log` transport; the `ℚ_p`-linearity and the comparison with `Factor` remain open. [Phase 6](../RESEARCH.md#phase-6--ismg_k-preserves-the-subgroups-of-finite-index-of-o_kμ-iutwallequivismnormlean) · [Phase 7](../RESEARCH.md#phase-7--ismg_k-stabilizes-the-open-subgroups-of-the-log-shell-iutwallequivismloglean)

```sh
lake env lean --stdin <<'LEAN'
import LocalClassFieldTheory.Reciprocity.ExistenceTheorem
#check PadicField.existence
#print axioms PadicField.existence
LEAN
```

### Stage 4 · Two distributions, one source file

`NYLL` advanced ten commits and `AnabelianGeometry` four from their last reviewed revisions. Both now contain the same blob, `b46db1023eb06f965f6a9427abe03f6293eeb581`, for `HenselianDivisionLift.lean`. Its declaration `GoodReductionJacobian.RelativeGroupLaw.exists_division_section_of_prescribed_residue` lifts a specified division point under a proper smooth commutative group law over a Henselian local ring, with the multiplier invertible in that ring. Anyone needing this lifting step can start from one source. Both snapshots use Lean 4.36.0. A port would need the local hypotheses and import closure checked on 4.32.0, with the source attribution retained. This review inspected the text and the blob IDs. [NYLL declaration](https://github.com/n-yamaguchi-0729/NYLL/blob/8c4c1d95c2e528e8d8e68f3a40494a3bfff21d01/Nyll/AbelianVarieties/Reduction/HenselianDivisionLift.lean#L23-L39) · [Same file in the distribution](https://github.com/n-yamaguchi-0729/AnabelianGeometry/blob/9e57a4b25eb3a2af4b9c3130f14e6956ac4ca01b/Nyll/AbelianVarieties/Reduction/HenselianDivisionLift.lean) · [Distribution notices](https://github.com/n-yamaguchi-0729/AnabelianGeometry/blob/9e57a4b25eb3a2af4b9c3130f14e6956ac4ca01b/NOTICE)

**Open review.** GitHub returned 300 paths in each comparison. The scope still to review is the other changes relevant to the anabelian inputs in Stage 4. [NYLL range](https://github.com/n-yamaguchi-0729/NYLL/compare/85d94d1c4ede2fc5ccd78348876dd22a290185e8...8c4c1d95c2e528e8d8e68f3a40494a3bfff21d01) · [AnabelianGeometry range](https://github.com/n-yamaguchi-0729/AnabelianGeometry/compare/a4333174539bf31de33dbf79212cf2d1c59a87d4...9e57a4b25eb3a2af4b9c3130f14e6956ac4ca01b)

### P7 · Compare the two ABC files before reviewing 1,250 commits

At the endpoints below, `TauCeti/NumberTheory/AbcConjecture.lean` has blob `c0a61e1d1d3c8012b3b6f497dfb8847bdc01acb9` and `FreyCurve/Abc.lean` has blob `8a910db7d65ed27844535f2ee168cd5232fcf3ff`. Both match across the range. The next reviewer can use those declarations as before and focus on changed dependencies and any new ABC or Szpiro results outside the two paths. The branch comparison returned the GitHub maximum of 300 paths, so the registry retains its earlier reviewed revision. [Compared commits](https://github.com/TauCetiProject/TauCeti/compare/5947ee3c22fa4df4a52bd5116217d409d4dc024f...4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc) · [ABC formulations](https://github.com/TauCetiProject/TauCeti/blob/4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc/TauCeti/NumberTheory/AbcConjecture.lean) · [Frey-curve implication](https://github.com/TauCetiProject/TauCeti/blob/4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc/TauCeti/AlgebraicGeometry/EllipticCurve/FreyCurve/Abc.lean)

### Public repository search · Two sources to revisit

The query `IUT "Corollary 3.12"` found these sources outside the December 4 registry. Search results can change over time.

| Source | Decision and follow-up |
|---|---|
| [laichunwing's 11a1 example](https://github.com/laichunwing/IUT-III-Corollary-312-Database/blob/2395240e86c15d44ad35ea9d810aff1cd8d850d8/p1_11a1.txt) · [scan definitions](https://github.com/laichunwing/IUT-III-Corollary-312-Database/blob/2395240e86c15d44ad35ea9d810aff1cd8d850d8/p5_full_scan.txt) | **Cite** for P7 / Stage 5. Five Python programs at this revision treat examples with `ℓ = 13`. The 11a1 inputs provide a point of comparison for an independent calculation. The scan uses an admissible-prime condition and separates two classes by an archimedean bound. Source inspected. Numerical outputs were not rerun. No license file appeared in the tree. |
| [DrAbx123's finite-cover recovery](https://github.com/DrAbx123/iut-lean/blob/02ab3deda6b296f74257138c28ff25ecb51aac67/Iut/Foundations/SourceTemperedFiniteRecovery.lean) | **Port candidate** for Stage 4. `Iut.SourceSemiGraphOfAnabelioids.CovObject.exists_finiteInclusion_preimage` recovers a finite geometric cover from the finite inclusion up to isomorphism, assuming finite constituent carriers and a root vertex. The model, license (Apache-2.0) and Lean version (4.30.0) are recorded. Compare its cover category with the local target before porting. Source inspected. |

Three other matches now have `skip` rows so the same search need not be screened from scratch. TalaatHarb supplies a reading guide, telleroutlook a certificate framework and Magnus Gille a separate abc investigation including work on composite atoms. Their recorded roles give a reviewer a reason to reopen them if their scope changes. [Reading guide](https://github.com/TalaatHarb/abc/tree/41d3680b160851e09c3f1c9e1a5ab9e1d0c21f77) · [Certificate framework](https://github.com/telleroutlook/abc-conjecture-verification/tree/b692fc6f980a869970ee90af98e6e56d67ee3264) · [Composite-atom development](https://github.com/Magnus-Gille/abc-conjecture/tree/2e3c38af48d25046bf8345ba68e968b8df77b313)
