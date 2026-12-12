# IUT Proof Explorer Research Roadmap

This roadmap organizes the research directions of **IUT Proof Explorer** and keeps them cleanly separated from the upstream multiradial reconstruction roadmap ([`Iut/Multiradial/ROADMAP.md`](Iut/Multiradial/ROADMAP.md)) of [`lana-agents/iut`](https://github.com/lana-agents/iut).

## 1. Guiding Principles

- **Do not duplicate upstream MR0–MR30.** Upstream actively tracks the 31-milestone multiradial algorithm (`DVdashStrip`, `coricProc`, `etalePicture`, `Ism`, `LGPLogThetaLattice`, `thm311_i/ii/iii`), `p`-adic Hodge theory / `[LocAn]`, and `shell_lint` shell removal.
- **Target structural obstructions, exact evaluations, and alternative paths.** Focus on problems where new Lean-verified theorems, explicit formulas, equivalences, or counterexamples can be obtained directly on top of `Iut.InitialThetaData`, `Iut.Wall`, `Iut.WallEquiv`, `Iut.Concrete`, `Iut.Implication`, and `Iut.Tripod`.
- **Every milestone requires a Lean artifact + audit.** No paper-only claim is treated as proved until formalized without `sorry`, `admit`, or non-standard axioms, and audited against `scripts/audit_trust.sh`, `scripts/shell_lint.sh --ratchet`, and `scripts/audit_axioms.sh`.

---

## 2. Research Tracks (Prioritized by Mathematical Importance & Feasibility)

### Track A — `(Ind2)` Orbit Geometry, Gap Closure, and Bad-Prime Behavior
- **Goal**: Completely characterize `ind2Term D i p c` and `WallEquiv.gap D` between `(Var)` (`Cor312VariantHolds`) and `(SS)` (`Wall.SSIneq`).
- **Why it matters**: `(Var)` holds and `(SS)` fails exactly when `−|log q|` lies in the window `(R − Δ(D), R]` (`WallEquiv.variant_and_not_ss_iff`), and `Δ(D) = 0` if and only if every `ind2Term` vanishes (`WallEquiv.gap_eq`, `WallEquiv.gap_eq_zero_iff_ind2Term`). Knowing when `ind2Term` vanishes, when it is strictly positive, and how large it can be determines whether the LANA `(9-1)` wall and the Scholze–Stix inequality are equivalent or separated by an explicit window.
- **Status**: Core results formalized (`Ind2Orbit.lean`): the exact value `ind2Term_eq` at every prime, `gap_pos` for every genuine `D`, and the upper bounds `gap_le_sum_log_add` / `gap_le_sum_log_of_tame`; consequences in `Synthesis.lean`. Open: the scaling exponent `κ` at wild places and at `p = 2` (`OPEN_PROBLEMS.md`, Problem 3).

### Track B — Indeterminacy Group Hierarchies (`Ism` vs `fieldAut` vs `tensorAut` vs `latticeAut`)
- **Goal**: Compare the `unitScalarAut` and `fieldAut` families with `tensorAut` (`∏_j Aut_{ℤ_p}(𝓘_{c j})`) and `latticeAut` through `thetaComponent` and `gap`.
- **Why it matters**: `IndAut.lean` deliberately enlarged `Ism` to `tensorAut`. Formally separating `fieldAut` (where `ind2Term = 0` unconditionally) from `tensorAut` isolates the exact source of any positive `(Ind2)` gap.
- **Status**: Core results formalized (`Ind2Tiers.lean`): the diamond `tier_chain`, `gapField_eq_zero`, `gapUnitScalar_eq_zero`, `gapFieldUnit_eq_zero`, and `exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero`; strictness `gapField_lt_gap` in `Synthesis.lean`. The open-stable gap vanishes by `Ind2Fidelity.gapOpenStable_eq_zero`. For [Problem 8(c)](OPEN_PROBLEMS.md#p8), steps 1–3 through `IsmLinear.ismLogEquiv_smul` are proved. The factor comparison and its zero-gap consequence remain open here. See the [fixed-coordinate comparison](prior-art/reviews.md#p8-fixed-ism). Also open is the value of the gap for `latticeAut` (only `ind2Term_le_ind2TermWith_latticeAut` is known).

### Track C — Container Log-Volume Formulas and Lower Bounds (`Iut/WallEquiv/VcI.lean`)
- **Goal**: Discharge global lower bounds on `logVol D (hullOf D (vcI D))`, prove `ShellExcessAdditive`, `PacketIndexFormulaGalois`, general `μ^log(R_I)`, and the exact archimedean defect formula `archDefect = log(N!)/(2N)`.
- **Why it matters**: Eliminates the remaining paper-only calculations in `Iut/WallEquiv/VcI.md` and feeds exact container bounds into non-derivability analyses.
- **Status**: The global lower bound is formalized (`ContainerAndWall.logVol_hull_vcI_ge`, `logVol_hull_vcI_pos`). Open: `ShellExcessAdditive`, `PacketIndexFormulaGalois`, and `archDefect` (`OPEN_PROBLEMS.md`, Problems 1, 2, 4).

### Track D — Extended Non-Derivability & Non-Identified-Copies `Wall` Models
- **Goal**: Determine what additional arithmetic/geometric constraints beyond `Thm311Package` (even including `0 ≤ V`, `LocalEstimate` upper bounds, and non-LGP / distorted transports) are insufficient vs. sufficient to derive `SSIneq` or `Corollary312Variant`.
- **Why it matters**: Pinpoints the exact missing arithmetic coupling between `V = log-vol(hull(VC(I)))` and `a = |log q|`.
- **Status**: Single-container results formalized (`ContainerAndWall.lean`: `bounded_nonDerivability`, `xi_forced_iff_linear`, `exists_lgpLaw_wall_iff_variant`; `Synthesis.lean`: `exists_lgpLaw_wall_not_thetaShift_iff_variant`). Open: the multi-container version (`OPEN_PROBLEMS.md`, Problem 5).

### Track E — `(Ind1)` Literal vs. IUT IV Readings & `ℓ`-Dependence
- **Goal**: Characterize exact fiber-uniformity conditions for `Cor312LiteralHolds ↔ Cor312VariantHolds` (`Iut/Concrete/Literal.lean`), and examine `ℓ`-growth sensitivity in `Theorem110Invariants.theorem110` (`Iut/Implication/Theorem110.lean`, related to upstream Issue #1).
- **Status**: Open for external contributors (see `OPEN_PROBLEMS.md`).

### Track F — Local-to-Global Bridges & `p = 2` Technical Gaps
- **Goal**: Discharge `Iut.Tripod.CyclicGraphBoundHyp` at `p = 2` (`Iut/Tripod/CyclicBound.lean`), connect `tate_nondegenerate` (`Orbicurve.affineOrbifold`) to `LocalThetaData.PivBad` (`TateTheoremB.lean`), and wire `[FrdI]` Theorem 6.4(iii)/(iv) (`Iut/NumberTheory/`, `Iut/Frobenioid/`).
- **Status**: Open (higher dependency cost; tracked alongside upstream interfaces).

---

## 3. Upstream Synchronization Policy

- Upstream base SHA is recorded in `RESEARCH.md`.
- Periodic merges from `lana-agents/iut` `main` should preserve all `Iut/WallEquiv/` research modules and re-run `.orchestra/validation.sh` in full.
