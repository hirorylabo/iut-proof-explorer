# Open Research Problems

Each problem below is formulated against the exact Lean 4 declarations in this repository and is designed to be worked on independently by a mathematician, Lean developer, or AI research agent without duplicating upstream MR0–MR30 tasks in [`Iut/Multiradial/ROADMAP.md`](Iut/Multiradial/ROADMAP.md).

Before starting any problem, read [`AGENTS.md`](AGENTS.md), [`CONTRIBUTING.md`](CONTRIBUTING.md), and [`RESEARCH.md`](RESEARCH.md). For work on the same questions in other repositories (what already exists, and what may be reused under which license), see [`PRIOR_ART.md`](PRIOR_ART.md); it also proposes three new problems (Proposals A–C), which get numbers here only when promoted.

---

## Problem 1: Additivity of the Packet Shell Excess (`ShellExcessAdditive`)

- **Target declaration**: `Iut.LocalConstruct.ShellExcessAdditive` in `Iut/WallEquiv/VcI.lean` (`line 631`)
  ```lean
  def ShellExcessAdditive (p : Nat.Primes) (c : ι → Place K) : Prop :=
    shellExcess p c = ∑ j, factorShellVol (finPart K (c j)) p
  ```
- **Mathematical background**: In a `ℚ_p`-tensor packet `T = ⊗_j K_{c j}` over places lying over `p`, `shellExcess p c` measures `log(μ(⊗_{ℤ_p} 𝓘_j) / μ(⊗_{ℤ_p} 𝓞_j)) / [T : ℚ_p]`, while `factorShellVol w p` measures `log(μ(𝓘_w) / μ(𝓞_w)) / [K_w : ℚ_p]` (IUT IV, Prop. 1.4(iii), p. 14). Choosing `ℤ_p`-linear maps `g_j : 𝓞_j ≃ₗ[ℤ_p] 𝓘_j`, the tensor map `⊗_j g_j` has determinant `det(⊗_j g_j) = ∏_j det(g_j)^{n / n_j}`, so its `p`-adic Haar modulus splits additively.
- **Dependencies**: `Iut/WallEquiv/VcI.lean`, `Iut/Concrete/LocalConstruct/LogShell.lean`, `Iut/Concrete/LocalConstruct/Volume.lean`, and `Iut/Reconstruction/Local/LogVolumeCompletion.lean` (`logVolume_logShell_completionAt`, [AbsTopIII] Prop. 5.8(iii)).
- **Prior attempts & known partial results**: The tame odd case (`Odd p` and `∀ j, ramIdx ≤ p - 2`) is already proved on the left-hand side via `shellExcess_eq_tame` (`Iut/WallEquiv/VcI.lean:414`). General `det(⊗_j g_j)` Haar-modulus additivity is not yet formalized in Lean.
- **Verification**:
  ```bash
  export XDG_CACHE_HOME="$PWD/.cache-home"
  lake env lean path/to/ProofModule.lean
  ./scripts/audit_trust.sh
  ./scripts/audit_axioms.sh
  ```

---

## Problem 2: Galois & General Packet Index Formula (`PacketIndexFormulaGalois`)

- **Target declarations**: `Iut.LocalConstruct.PacketIndexFormulaGalois` in `Iut/WallEquiv/VcI.lean` (`line 640`), and the general formula `μ^log(R_I) = -½(d_I - d_T) log p` described in `Iut/WallEquiv/VcI.md` §2(a) & §5.1.
  ```lean
  def PacketIndexFormulaGalois (p : Nat.Primes) (w : FinitePlace K)
      (hw : residueChar w = p) (m : ℕ) : Prop := ...
    IsGalois ℚ_[p] (completionAt K w) →
      orderVol p (fun _ : Fin m => Place.finite w) =
        -(((m : ℝ) - 1) / 2) * differentExponent K w * Real.log p
  ```
- **Mathematical background**: The index `[(R_I)^∼ : R_I]` between the maximal order `(R_I)^∼` and the tensor order `R_I = ⊗_{ℤ_p} 𝓞_{c j}` satisfies `[(R_I)^∼ : R_I]² = disc(R_I) / disc((R_I)^∼)`. In the Galois diagonal packet `K_w^{⊗ m}`, `K_w^{⊗ m} ≅ K_w^{n^{m-1}}` (`n = [K_w : ℚ_p]`) and `disc(⊗^m 𝓞_w) = disc(𝓞_w)^{m n^{m-1}}`, giving `μ^log(R_I) = -((m-1)/2) d_w log p`.
- **Dependencies**: `Iut/WallEquiv/VcI.lean`, `Iut/Concrete/LocalConstruct/MaximalOrder.lean`, `Iut/Concrete/LocalConstruct/LocalDifferent.lean`, `Iut/Concrete/LocalConstruct/ResidueField.lean`.
- **Prior attempts & known partial results**: `orderVol_nonpos`, `orderVol_eq_zero` (odd unramified), and the lower bound `neg_sum_differentExponent_mul_log_le_orderVol` (`-d_I log p ≤ orderVol`) are proved (`VcI.lean:102-136`). Exact equality in the Galois and general cases remains open in Lean (checked numerically in `VcI.md` §2(a)).
- **Verification**: Prove `PacketIndexFormulaGalois` (and optionally a `≤` upper bound for `orderVol` on `K_w^{⊗ m}`) without extra assumptions, run `lake env lean`, and verify `#print axioms` shows only `[propext, Classical.choice, Quot.sound]`.

---

## Problem 3: The Log-Shell Scaling Exponent `κ` at Wild Places and at `p = 2`

- **Target declarations**: `Iut.LocalConstruct.logShellExp` (`Iut/WallEquiv/Ind2Orbit.lean:485`), `Iut.WallEquiv.ind2Exp` (`Iut/WallEquiv/Ind2Orbit.lean:1170`), `Iut.LocalConstruct.logShellRadius` (`Iut/WallEquiv/VcI.lean:464`), and `Iut.WallEquiv.ind2Term` (`Iut/WallEquiv/Gap.lean:747`).
- **Mathematical background**: `ind2Term_eq` (`Ind2Orbit.lean:1224`) already gives the exact value at **every** prime: `ind2Term D i p c = (ord_p(q^{j²}) − κ)·log p`, where `κ = logShellExp w y = max { k ∈ ℤ | y·𝓘_w ⊆ p^k·𝓘_w }` for `y = q^{j²}`. In the odd tame case (`ramIdx ≤ p - 2`) `𝓘_w` is an `𝓞_w`-fractional ideal and `κ = ⌊ord_p y⌋` (`logShellExp_eq_floor_of_tame`), so `ind2Term = {ord_p(q^{j²})}·log p` (`ind2Term_eq_fract_of_tame`). At `p = 2` or at wildly ramified places (`e_w > p - 2`), IUT IV, Prop. 1.2(i) only sandwiches `𝓘_w` between `(2p)⁻¹ p^a 𝓞_w` and `(2p)⁻¹ p^{-b} 𝓞_w` (`logLatticeA`, `logLatticeB`), `𝓘_w` need not be an `𝓞_w`-module, and `κ` is only known up to that slack. The open problem is to compute `κ` (equivalently the wild `ind2Term`, and the radius `logShellRadius`) from `ord_p y`, `e_w`, and the structure of `log_p(𝓞_w^×)`.
- **Dependencies**: `Iut/Concrete/LocalConstruct/LogLattice.lean`, `Iut/Concrete/LocalConstruct/FactorShell.lean`, `Iut/WallEquiv/Ind2Orbit.lean`, `Iut/WallEquiv/VcI.lean`, `Iut/WallEquiv/Gap.lean`.
- **Prior attempts & known partial results**: `logShellExp_gt` / `logShellExp_le` (sandwich), `ind2Exp_le_ordp` (`κ ≤ ord_p y`), `ind2Term_lt_log_add` (`ind2Term < log p + 3 + log e_w` at wild places), `ind2Term_two_unramified` (`p = 2`, `e_w = 1`: `ind2Term ∈ {0, log 2, 2·log 2}`), `ind2Term_ge_of_isBadK` (`≥ log p / (2ℓ[F : ℚ])` at bad places), `exists_isGreatest_logShellRadius` (`VcI.lean:469`), and `abs_shellDefect_add_orderVol_le` (`VcI.lean:316`). No closed formula for `κ` at `p = 2` or at wild places is formalized.
- **Verification**: Prove a closed formula for `logShellExp w y` (or `ind2Exp`) when `e_w > p - 2` or `p = 2`, at least for a non-trivial family (e.g. `K_w/ℚ_2` unramified of degree `f > 1`, or `K_w = ℚ_p(ζ_p)`), verified via `lake env lean`, `./scripts/audit_trust.sh`, and `#print axioms`.

---

## Problem 4: Exact Archimedean Hull Defect (`archDefect = log(N!)/(2N)`)

- **Target declaration**: `Iut.LocalTheory.archDefect` in `Iut/WallEquiv/Gap.lean` (`line 459`)
  ```lean
  noncomputable def archDefect (c : ι → Place K) : ℝ :=
    componentVol K .infinite c (leastHull .infinite c (logShell K .infinite c)) -
      componentVol K .infinite c (logShell K .infinite c)
  ```
- **Mathematical background**: When all `m = |I|` archimedean factors are `ℂ`, `T = ℂ^{⊗ m} ≅ ℂ^N` with `N = 2^{m-1}`. The archimedean log-shell `archLogShell` is a `2N`-dimensional Euclidean ball of radius `√N π^m` in the direct-sum coordinates (`ArchLogShell.lean`), while `archIntegral` (`B_I`) is the product of `N` unit discs. Computing the exact ratio of Lebesgue measures yields `archDefect = log(N!)/(2N)` (`VcI.md` §2(e)), sharpening the `|I| log(√2 π)` upper bound.
- **Dependencies**: `Iut/Concrete/LocalConstruct/ArchLogShell.lean`, `Iut/WallEquiv/Gap.lean`, Mathlib Lebesgue measure of Euclidean balls (`MeasureTheory.Measure.addHaar_ball` / `Complex.volume_ball`).
- **Prior attempts & known partial results**: `archDefect_pos` (`0 < archDefect` when two factors are complex, `Gap.lean:468`) is proved, and the hull volume is pinned between `|I|·log π ≤ μ^log(hull 𝓘_∞)` (`LocalConstruct.card_mul_log_pi_le_componentVol_leastHull_archLogShell`, `Iut/WallEquiv/ContainerAndWall.lean:131`) and `μ^log(hull 𝓘_∞) ≤ |I|·log(√2 π)` (`componentVol_archLogShell_le_leastHull_le`, `VcI.lean:653`). The exact values `μ^log(hull 𝓘_∞) = m·log π + ½·log N` and `μ^log(𝓘_∞) = m·log π + ½·log N − log(N!)/(2N)` are paper-only (`VcI.md` §2(e)).
- **Verification**: Prove `archDefect c = Real.log (Nat.factorial N) / (2 * N)` (for complex tuples, `N = 2^{m-1}`), or as an intermediate step the exact hull volume `m·log π + ½·log N`; audit via `lake env lean` and `#print axioms`.

---

## Problem 5: Do the Multi-Container Constraints Force the Scholze–Stix Wall Without `ThetaShift`?

- **Target declarations**: `Iut.Wall.MultiContainer` (`Iut/Wall/MultiContainer.lean:114`), `MultiContainer.Wall3` (`:301`), `MultiContainer.VolCompat` (`:277`), `MultiContainer.SHE3` / `Multiradial3` / `DistinctKummer` / `Alien3` (`Iut/Wall/MultiConstraints.lean:65`, `:94`, `:130`, `:135`), `Iut.Wall.EtaAlg.LGPLaw` (`Iut/Wall/Checks.lean:93`), `Iut.Wall.EtaAlg.APT` (`Iut/Wall/Constraints.lean:196`), and `Iut.Wall.EtaAlg.ThetaShift` (`Iut/Wall/MultiContainer.lean:105`).
- **Mathematical background**: For a **single** container the question is settled: an algorithm with `LGPLaw`, `SHESides`, `Multiradial`, `IPL` and `Wall` exists iff `Corollary312Variant` holds (`Wall.exists_lgpLaw_wall_iff_variant`, `Iut/WallEquiv/ContainerAndWall.lean:624`), even when `¬ ThetaShift` is required as well (`Synthesis.exists_lgpLaw_wall_not_thetaShift_iff_variant`, `Iut/WallEquiv/Synthesis.lean`); so under those constraints `ThetaShift` is exactly what separates (SS) from (Var). The realizing algorithm `Wall.shiftAlg` has a single side and violates (C9) APT (`Synthesis.not_apt_shiftAlg`). In the **multi-container** model, under `ThetaShift` both (C2) `SHE3` and (C6) `Multiradial3` force (C11) `VolCompat` and `Wall3 ↔ SSIneq` (`wall3_iff_ss_of_she3`, `wall3_iff_ss_of_multiradial3`); `Wall3 → Corollary312Variant` holds unconditionally (`variant_of_wall3`); under `VolCompat`, `Wall3 ↔ Wall D M.alg` (`wall3_iff_wall_of_volCompat`); and `chainModel D k` (`k ≠ 0`) satisfies `Alien3` but violates `VolCompat`, `SHE3` and `Multiradial3`. Without `ThetaShift` it is open whether the transported constraints still force the Scholze–Stix wall.
- **Open question**: Is there, for every `D`, an `M : MultiContainer D` with `M.alg.LGPLaw`, `M.alg.APT`, `M.SHE3`, `M.Multiradial3`, `M.DistinctKummer`, `M.Alien3`, `M.VolCompat`, and `M.Wall3 ↔ Corollary312Variant (concreteVariantData D)`? Or do these constraints force `M.Wall3 → SSIneq D`? Sub-questions: (a) without `ThetaShift`, does `SHE3` or `Multiradial3` still imply `VolCompat` for `LGPLaw` algorithms? (b) single-container warm-up: does `Wall.exists_lgpLaw_wall_iff_variant` survive adding `A.APT`? Note that `SHESides` only constrains choices over the `q`-pilot BPS `A.qBPS h`, while `SetTransport` quantifies over all BPS. A natural candidate for the positive answer is a two-theater model in the style of `negModel` with a two-sided `shiftAlg` whose outputs are stable under the Kummer maps.
- **Dependencies**: `Iut/Wall/EtaAlg.lean`, `Iut/Wall/Constraints.lean`, `Iut/Wall/Checks.lean`, `Iut/Wall/MultiContainer.lean`, `Iut/Wall/MultiConstraints.lean`, `Iut/WallEquiv/ContainerAndWall.lean`, `Iut/WallEquiv/Synthesis.lean`.
- **Verification**: Construct the model (or prove the implication) in Lean, passing `./scripts/shell_lint.sh --ratchet` (no new `Prop`-field structures) and `./scripts/audit_axioms.sh`.

---

## Problem 6: Exact Fiber-Uniformity Boundary Between `Cor312LiteralHolds` and `Cor312VariantHolds`

- **Target declarations**: `Iut.Cor312VariantHolds`, `Iut.Cor312LiteralHolds`, `Iut.InitialThetaData.rhs_le_rhsLit`, `Iut.cor312Literal_of_variant` (`Iut/Concrete/ThetaRegion.lean`, `Iut/Concrete/Literal.lean`).
- **Mathematical background**: `Cor312VariantHolds` places the theta value `q^{j²}` at the single distinguished label `j` (IUT IV Steps (iv)–(v)), whereas `Cor312LiteralHolds` takes the union over all label permutations `(Ind1)` of `S_{j+1}`. `Literal.lean` proves `Cor312VariantHolds → Cor312LiteralHolds` and notes that the literal hull at tuple `c` is governed by `min_l ord_p(q_{c(l)})` rather than the fiber average; mixed-reduction primes (where good and bad places lie over the same `p`, as for the points produced by the Belyi reduction; see the module docstring of `Literal.lean`) give `min_l = 0`.
- **Dependencies**: `Iut/Concrete/Literal.lean`, `Iut/Concrete/Ind1Invariance.lean`, `Iut/Concrete/ThetaRegion.lean`.
- **Prior attempts & known partial results**: `Ind1Invariance.lean` proves `(Ind1)`-invariance of single-label hulls (`InitialThetaData.rhsDataOn_singleton`, `Ind1Invariance.lean:700`) and `Literal.lean` proves `rhs_le_rhsLit` (`:84`). The module docstring of `Literal.lean` states the coincidence under fiber-uniformity informally; no Lean theorem characterizes the exact gap `rhsDataLit.rhs - rhsData.rhs` or proves the converse under fiber-uniformity of `ord_p(q_v)` above each `p ∈ D.badChars`.
- **Verification**: Prove `rhsDataLit.rhs = rhsData.rhs` under explicit fiber-uniformity of `ordp` on `D.placeSect` (or `c ↦ qOrder` constancy over `p`), and/or prove strict separation `rhsData.rhs < rhsDataLit.rhs` when two places of `D.placeSect` over a bad prime have distinct `ordp(q_v)`!

---

## Problem 7: `ℓ`-Growth Sensitivity of Theorem 1.10, and Two Upstream-Documented Gaps

- **Primary target (`ℓ`-sensitivity, upstream Issue #1)**: `Iut.Theorem110Invariants.theorem110` (`Iut/Implication/Theorem110.lean:245`) derives `(1/6)·log(q) ≤ (1 + 20·d_mod/ℓ)·(log d + log f) + 20·(e*_mod·ℓ + η_prm)` from `Corollary312Variant`, for the prime `ℓ` of the initial Θ-datum (`Iut.AdmissiblePrimeData`, `Iut/Cor312/ThetaData/AdmissiblePrime.lean:111`). Issue #1 (`jacobalansussman`, gist `SzpiroFromVariant.lean`) observes that `Cor312VariantHolds` places no upper bound on `ℓ` and, for `ℓ ≈ 3·log N`, forces Szpiro-type bounds. The problem is to state and prove in this repository the resulting bound as an explicit function of `ℓ`, and to determine for which `ℓ` (relative to the conductor) the admissibility conditions can be met, so that the strength of `Cor312VariantHolds` is quantified inside the codebase.
- **Secondary targets (documented upstream as not formalized; coordinate with [`lana-agents/iut`](https://github.com/lana-agents/iut) before starting)**:
  1. `Iut.Tripod.CyclicGraphBoundHyp` (`Iut/Tripod/CyclicBound.lean:239`): the full-strength bound including the places over `2`. Only the odd-place form `CyclicBoundOddHyp` is proved (`Iut.Tripod.cyclicBoundOdd`, `Iut/Tripod/CyclicIsogeny.lean:1175`), and that is what the proof of IUT IV, Corollary 2.2 consumes.
  2. `Iut.InitialThetaData.tate_nondegenerate` (`Iut/Cor312/ThetaData/TateTheoremB.lean:198`) is stated for the geometric presentation `Orbicurve.affineOrbifold`; relating it to `Iut.LocalThetaData.PivBad` (`Iut/Cor312/ThetaData/LocalConditions.lean:237`) needs invariance of the tempered group under a change of Weierstrass model and a geometric-to-Galois comparison (module docstring of `TateTheoremB.lean`).
- **Dependencies**: `Iut/Implication/Theorem110.lean`, `Iut/Cor312/ThetaData/AdmissiblePrime.lean`, `Iut/Tripod/`, `Iut/Cor312/ThetaData/`.
- **Verification**: Build with `lake build --wfail`, then run `./scripts/audit_trust.sh` and `./scripts/audit_axioms.sh`.

---

<a id="p8"></a>

## Problem 8: An (Ind1)-Faithful Tier, and the Formal Bridge from `Ism`

**First read for part (c), updated 2026-12-12.** A [fixed-coordinate construction in another Lean project](prior-art/reviews.md#p8-fixed-ism) treats scaled shells and tensor packets. Compare it with [`InducedBy` and `IsmFactorStatement`](Iut/WallEquiv/IsmStatements.lean#L113-L132) before starting. Our target requires a specific induced linear equivalence on `Factor`. Equality of sets in one realization does not by itself supply that witness.

- **Target declarations**: `Iut.WallEquiv.Ind2Tiers.ind2TermWith`, `Iut.WallEquiv.Ind2Tiers.gapWith` (`Iut/WallEquiv/Ind2Tiers.lean`), `Iut.WallEquiv.Ind2Fidelity.OpenStable` / `openStableAut` (`Iut/WallEquiv/Ind2Fidelity.lean`), and `Iut.Multiradial.PrimeStrip.Ism` (`Iut/Multiradial/PrimeStrip/Kummer.lean`).
- **Known results and remaining comparison.** In the setting of their Definition 7.3, Minamide–Tsujimura identify the natural map from `ℤ_p^×` to `Ism(G_K)` as an isomorphism under the hypothesis that the residue field’s absolute Galois group is not pro-prime-to-`p`. For finite residue fields this group has a cyclic quotient of order `p`. The Lean zero-gap theorems use the specified unit-scalar, open-stable or mixed field/unit families. Part (c) asks for the map from the source's lattices into that formalization. Separately, Urahigashi's Theorem 7.1 proposes that the combined (Ind1) and (Ind2) maps reach the `tensorAut` hull at small places. Part (a) asks for that comparison on the Lean definitions. [Minamide–Tsujimura, Remark 7.3.1 and Theorem 7.4](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1973.pdf#page=59) · [Urahigashi, §7](https://doi.org/10.5281/zenodo.24572663)
- **Tasks**: (a) define a tier of tensor products of `c_i·α_{i,+}` (needs the mono-anabelian `α ↦ α_+`, or, as a stand-in, the trace-preserving lattice automorphisms) and prove or refute `gapWith = gap D` at small places; (b) decide the wild places and `p = 2`; (c) prove, for `ι ∈ Ism p K`, that `ι` stabilizes every finite-index subgroup of `latticeH p K ⊤` (**done** for `K` finite over `ℚ_p`: `IsmNorm.map_eq_of_relIndex_ne_zero` in `Iut/WallEquiv/IsmNorm.lean`, by norm maps and `PadicField.existence`; `RESEARCH.md` Phase 6), and transport along `log` to `OpenStable` (steps 1 and 2 **done** in `Iut/WallEquiv/IsmLog.lean`: `IsmLog.toRec_mem_Ism` puts `Ism p K` inside upstream's `Reconstruction.Ism`, and `IsmLog.ismLogEquiv_mem_of_le` shows that upstream's `ismLogEquiv` maps every additive subgroup between `p^n·𝓘_K` and `𝓘_K` into itself; `RESEARCH.md` Phase 7. Step 3 **done** in `Iut/WallEquiv/IsmLinear.lean`: `IsmLinear.ismLogEquiv_smul` shows that `ismLogEquiv` is `ℚ_p`-linear on `K`, through continuity and the general `PadicSmul.map_smul_of_continuous_padic`; `RESEARCH.md` Phase 8. Open: step 4, the factor automorphism through `K_v ≃ L_v` and `factorMk` with `OpenStable` (`IsmStatements.IsmFactorStatement`), and the resulting zero gap of the image of (Ind2) (`IsmStatements.GapIsmStatement`); both are stated in `Iut/WallEquiv/IsmStatements.lean`).
- **Verification**: `lake env lean` on the new module, `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`, then `./scripts/audit_trust.sh` and `./scripts/audit_axioms.sh`.
