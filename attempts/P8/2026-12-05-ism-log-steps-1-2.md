# Problem 8 (c): `Ism(G_K)` and the open subgroups of the log-shell, steps 1 and 2

- **Problem:** P8 (c), the formal bridge from `Multiradial.PrimeStrip.Ism` to `Ind2Fidelity.OpenStable`
- **Claim issue:** none (before the claim process)
- **Date and contributor:** 2026-12-05, repository owner; agent: Claude Code
- **Base commit:** `bc7726d` (after the first half, `Iut/WallEquiv/IsmNorm.lean`, in `7ea89dc`)
- **Outcome:** partial (steps 1 and 2 of 4 proved; merged in PR #15)

## Statement

Steps 1 and 2 of the four listed in the module docstring of `Iut/WallEquiv/IsmNorm.lean`:

1. `IsmLog.toRec_mem_Ism`: every `ι ∈ Multiradial.PrimeStrip.Ism p K` lies in upstream's `Reconstruction.Ism p (PadicAlgCl p) K`.
2. `IsmLog.ismLogEquiv_mem_of_le`: for `K` finite over `ℚ_p`, `ι ∈ Ism p K` and an additive subgroup `N` with `p^n·𝓘_K ⊆ N ⊆ 𝓘_K`, upstream's `ismLogEquiv (toRec ι)` maps `N` into `N`.

The exact signatures are in [`Iut/WallEquiv/IsmLog.lean`](../../Iut/WallEquiv/IsmLog.lean).

## What compiles

`Iut/WallEquiv/IsmLog.lean` at `41c7179`: `lake env lean` exit 0 with no warnings; `#print axioms` on all 19 declarations of `Iut.WallEquiv.IsmLog` gives `[propext, Classical.choice, Quot.sound]`. The research branch at `879a736` passed `./scripts/cloud_ci.sh` on 2026-12-06.

## Remaining goal

No Lean statement yet for either remaining step.

- **Step 3:** the `ℚ_p`-linearity of `ismLogEquiv ι` on `K`. Step 2 with `N = p^n·𝓘_K` gives continuity, and additivity with the density of `ℕ` in `ℤ_p` would give `ℤ_p`-linearity, but this needs `𝓘_K` to be `ℤ_p`-stable inside `\bar{ℚ}_p`, which is not formalized. The completion side has it: `Ind2Orbit.padicEmb_mul_mem_logShell`.
- **Step 4:** the factor automorphism `g_ι : Factor ≃ₗ[ℚ_p] Factor` through `K_v ≃ L_v` (`eL`) and `factorMk`, with `g_ι ∈ factorAut` and `OpenStable p v g_ι`.

Until both are done, `gapOpenStable_eq_zero` does not formally apply to the image of (Ind2).

## Routes tried

The route that worked is recorded in [`RESEARCH.md`](../../RESEARCH.md) §4, Phase 7: pull `N` back to `latticeOf K N ≤ latticeH p K ⊤`, which contains the `p^n`-th powers of the units of norm one; these have finite index (`index_powRange_ne_zero`), so `IsmNorm.mem_of_mem_of_relIndex_ne_zero` applies.

## Prior work checked

Minamide–Tsujimura prove the stronger `Ism(G_K) = ℤ_p^×` on paper (RIMS-1973, Theorem 7.4). Upstream `Iut/Reconstruction/Local/LogShellGalois.lean` provides `ismLogEquiv` and `ismLogEquiv_logShell`; no pinned dependency has a finite-index statement for `Ism`.
