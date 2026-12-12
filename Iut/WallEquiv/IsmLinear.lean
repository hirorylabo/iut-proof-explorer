/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.IsmStatements
import Iut.WallEquiv.PadicSmul

/-!
# `ismLogEquiv ι` is `ℚ_p`-linear on `K`

Step 3 of Problem 8 (c) (`OPEN_PROBLEMS.md`; the steps are listed in the module docstring of
`Iut/WallEquiv/IsmLog.lean`). Nothing here proves `Wall`, `SSIneq`, `Cor312VariantHolds` or ABC.

For `K` finite over `ℚ_p` inside `\bar{ℚ}_p` and `ι ∈ Multiradial.PrimeStrip.Ism p K`,
upstream's `Reconstruction.ismLogEquiv (toRec ι)` is a priori only an additive automorphism of
`\bar{ℚ}_p` (it is `ℚ`-linear, being induced on `ℚ ⊗ O^{×μ}`). Here:

* `ismLogEquiv_mem`: it maps `K` into `K` (upstream `Reconstruction.ismLogEquiv_mem`).
* `continuous_restrict`: its restriction `restrict hι : K →+ K` is continuous. The log-shell
  `shell K` lies between the unit ball of `K` (`mem_shell_of_norm_le_one`, from upstream
  `closedBall_subset_logShell` and `hball_auto`) and `p^{-m}` times it (`exists_norm_pow_mul_le`,
  from `logShell_isBounded`), so the `p^n·shell K` form a basis of neighbourhoods of `0` in `K`,
  and step 2 (`IsmLog.ismLogEquiv_mem_of_le` with `N = p^n·shell K`) says that the restriction
  maps each of them into itself.
* **`ismLogEquiv_smul`** (step 3):
  `ismLogEquiv (toRec ι) (c • y) = c • ismLogEquiv (toRec ι) y` for `c ∈ ℚ_p` and `y ∈ K`, by
  the general `PadicSmul.map_smul_of_continuous_padic` (continuous additive maps are
  `ℚ_p`-linear, Mathlib only). `linearEquiv hι : K ≃ₗ[ℚ_[p]] K`
  packages the restriction, and `ismLinearStatement` is `IsmStatements.IsmLinearStatement`.
* `IsmV.ismLogEquiv_smul`, `IsmV.linearEquiv`: the same for `IsmV D v` and `L_v = ι(K_v)`.

The valued side is done for an abstract `p`-adic field `k` with an embedding
`f : k →ₐ[ℚ_p] \bar{ℚ}_p` (`mem_logShell_of_norm_le_one`, `exists_norm_pow_mul_le_of_mem_logShell`)
and then applied to `k = K`: on `K` the canonical valuation of upstream `PadicSub` and the norm
of `\bar{ℚ}_p` give two norm structures that are not definitionally equal.

The module docstring of `IsmLog.lean` expected step 3 to need the `ℤ_p`-stability of `𝓘_K`
inside `\bar{ℚ}_p`; the route through continuity does not use it.

## Labels

`Ism`, `ismLogEquiv`, `Iut.logShell` are the upstream definitions with their documented model
choices (`Ism` without continuity, so the statements hold a fortiori for IUT's `Ism(G)`); the
continuity on each `K` is proved here, not assumed.
-/

noncomputable section

namespace Iut

namespace WallEquiv

namespace IsmLinear

open Multiradial.PrimeStrip IsmLog

variable {p : ℕ} [Fact p.Prime]

/-! ### The norm of `p` in `\bar{ℚ}_p` -/

lemma norm_p_pos : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [norm_pos_iff]
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

lemma norm_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]

/-! ### `shell K` between the unit ball of `K` and `p^{-m}` times it -/

section LogShell

/-! The valued side, for an abstract `p`-adic field `k` with an embedding into `\bar{ℚ}_p`.
Here `k` carries only its valuation and the norm `Valued.toNormedField` it induces, the structures
for which upstream `Iut.logShell k p` is stated. -/

open scoped Valued

variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [CompleteSpace k] [CharZero k]

/-- **The preimage of the unit ball of `\bar{ℚ}_p` lies in the log-shell** (upstream
`closedBall_subset_logShell`; the unit balls of the valuation of `k` and of the norm of
`\bar{ℚ}_p` agree, `hball_auto`, `nrm_map`). -/
theorem mem_logShell_of_norm_le_one (f : k →ₐ[ℚ_[p]] PadicAlgCl p) {y : k} (h : ‖f y‖ ≤ 1) :
    y ∈ Iut.logShell k p := by
  refine Iut.closedBall_subset_logShell (Fact.out : p.Prime)
    (Reconstruction.norm_p_lt_one_auto (p := p) (k := k)) ?_
  rw [mem_closedBall_zero_iff, Reconstruction.hball_auto (p := p), ← PadicField.nrm_map f]
  exact h

omit [CompleteSpace k] in
/-- **The log-shell is bounded in `\bar{ℚ}_p`**: `‖p^m·f(y)‖ ≤ 1` for one `m` and every `y` in
the log-shell (upstream `logShell_isBounded`). -/
theorem exists_norm_pow_mul_le_of_mem_logShell (f : k →ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ m : ℕ, ∀ y ∈ Iut.logShell k p, ‖(p : PadicAlgCl p) ^ m * f y‖ ≤ 1 := by
  have hpk := Reconstruction.norm_p_lt_one_auto (p := p) (k := k)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    (Iut.logShell_isBounded (Fact.out : p.Prime) hpk)
  have hM1 : (0 : ℝ) < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hM1) hpk
  refine ⟨m, fun y hy => ?_⟩
  have hle : ‖(p : k) ^ m * y‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖(p : k)‖ ^ m * ‖y‖ ≤ (max M 1)⁻¹ * max M 1 :=
          mul_le_mul hm.le ((hM y hy).trans (le_max_left M 1)) (norm_nonneg _)
            (inv_nonneg.2 hM1.le)
      _ = 1 := inv_mul_cancel₀ hM1.ne'
  rw [Reconstruction.hball_auto (p := p), ← PadicField.nrm_map f, map_mul, map_pow,
    map_natCast] at hle
  exact hle

end LogShell

section Shell

open scoped Reconstruction.PadicSub

/-- `shell K ⊆ K`. -/
lemma mem_of_mem_shell {y : PadicAlgCl p} (hy : y ∈ shell K) : y ∈ K := by
  have h : y ∈ (shell K : Set (PadicAlgCl p)) := hy
  rw [coe_shell] at h
  obtain ⟨z, -, rfl⟩ := h
  exact z.2

/-- **The unit ball of `K` lies in `shell K`** (`mem_logShell_of_norm_le_one` for the canonical
valuation of `K` and `coe_shell`). -/
theorem mem_shell_of_norm_le_one {y : PadicAlgCl p} (hy : y ∈ K) (h : ‖y‖ ≤ 1) :
    y ∈ shell K := by
  have hmem : y ∈ (shell K : Set (PadicAlgCl p)) := by
    rw [coe_shell]
    exact ⟨⟨y, hy⟩, mem_logShell_of_norm_le_one K.val h, rfl⟩
  exact hmem

/-- **`shell K` is bounded**: `‖p^m·y‖ ≤ 1` for one `m` and every `y ∈ shell K`
(`exists_norm_pow_mul_le_of_mem_logShell` and `coe_shell`). -/
theorem exists_norm_pow_mul_le :
    ∃ m : ℕ, ∀ y ∈ shell K, ‖(p : PadicAlgCl p) ^ m * y‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_norm_pow_mul_le_of_mem_logShell (p := p) (k := K) K.val
  refine ⟨m, fun y hy => ?_⟩
  have h : y ∈ (shell K : Set (PadicAlgCl p)) := hy
  rw [coe_shell] at h
  obtain ⟨z, hz, rfl⟩ := h
  exact hm z hz

end Shell

/-! ### The restriction of `ismLogEquiv ι` to `K` -/

variable {ι : OxMuBar p ≃* OxMuBar p}

omit [FiniteDimensional ℚ_[p] K] in
/-- `ismLogEquiv ι` maps `K` into `K` (upstream `Reconstruction.ismLogEquiv_mem`). -/
theorem ismLogEquiv_mem (hι : ι ∈ Ism p K) {y : PadicAlgCl p} (hy : y ∈ K) :
    Reconstruction.ismLogEquiv (toRec ι) y ∈ K := by
  have h := Reconstruction.ismLogEquiv_mem (toRec_mem_Ism hι) ⊥
    (IntermediateField.mem_bot.2 ⟨⟨y, hy⟩, rfl⟩)
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 h
  change Reconstruction.ismLogEquiv (toRec ι) (algebraMap K _ ⟨y, hy⟩) ∈ K
  rw [← hz]
  exact z.2

/-- The restriction `K →+ K` of `ismLogEquiv (toRec ι)`. -/
def restrict (hι : ι ∈ Ism p K) : K →+ K where
  toFun y := ⟨Reconstruction.ismLogEquiv (toRec ι) y, ismLogEquiv_mem hι y.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

omit [FiniteDimensional ℚ_[p] K] in
@[simp]
lemma coe_restrict (hι : ι ∈ Ism p K) (y : K) :
    ((restrict hι y : K) : PadicAlgCl p) = Reconstruction.ismLogEquiv (toRec ι) y := rfl

/-- `p^n·z` is sent to `p^n·w` with `w ∈ shell K`, for `z ∈ shell K` (step 2 with
`N = p^n·shell K`). -/
lemma exists_ismLogEquiv_pow_mul (hι : ι ∈ Ism p K) (n : ℕ) {z : PadicAlgCl p}
    (hz : z ∈ shell K) : ∃ w ∈ shell K,
      Reconstruction.ismLogEquiv (toRec ι) ((p : PadicAlgCl p) ^ n * z) =
        (p : PadicAlgCl p) ^ n * w := by
  set N := (shell K).map (AddMonoidHom.mulLeft ((p : PadicAlgCl p) ^ n))
  have hlow : ∀ y ∈ shell K, (p : PadicAlgCl p) ^ n * y ∈ N := fun y hy => ⟨y, hy, rfl⟩
  have hup : N ≤ shell K := by
    rintro _ ⟨y, hy, rfl⟩
    change (p : PadicAlgCl p) ^ n * y ∈ shell K
    rw [← Nat.cast_pow, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ hy _
  obtain ⟨w, hw, hw'⟩ := ismLogEquiv_mem_of_le hι hlow hup (hlow z hz)
  exact ⟨w, hw, hw'.symm⟩

/-- **The restriction of `ismLogEquiv ι` to `K` is continuous.** -/
theorem continuous_restrict (hι : ι ∈ Ism p K) : Continuous (restrict hι) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_norm_pow_mul_le (K := K)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt_one (p := p))
  have hr := norm_p_pos (p := p)
  refine ⟨‖(p : PadicAlgCl p)‖ ^ (m + k), pow_pos hr _, fun {y} hy => ?_⟩
  rw [map_zero, Subtype.dist_eq, coe_restrict, ZeroMemClass.coe_zero, dist_zero_right]
  rw [Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right] at hy
  have hp0 : ((p : PadicAlgCl p) ^ (m + k)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  set z := ((p : PadicAlgCl p) ^ (m + k))⁻¹ * y with hz
  have hpK : (p : PadicAlgCl p) ∈ K := K.natCast_mem p
  have hzK : z ∈ K := by
    refine K.mul_mem (K.inv_mem ?_) y.2
    exact pow_mem hpK (m + k)
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos hr _), mul_one]
    exact hy.le
  obtain ⟨w, hw, hw'⟩ := exists_ismLogEquiv_pow_mul hι (m + k) (mem_shell_of_norm_le_one hzK hzn)
  have hyz : (y : PadicAlgCl p) = (p : PadicAlgCl p) ^ (m + k) * z := by
    rw [hz, mul_inv_cancel_left₀ hp0]
  rw [hyz, hw', pow_add, mul_comm ((p : PadicAlgCl p) ^ m), mul_assoc, norm_mul, norm_pow]
  calc ‖(p : PadicAlgCl p)‖ ^ k * ‖(p : PadicAlgCl p) ^ m * w‖ ≤ ‖(p : PadicAlgCl p)‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (hm w hw) (pow_nonneg hr.le _)
    _ < ε := by rw [mul_one]; exact hk

/-- **Step 3: `ismLogEquiv ι` is `ℚ_p`-linear on `K`**, for `K` finite over `ℚ_p` and
`ι ∈ Ism p K`. -/
theorem ismLogEquiv_smul (hι : ι ∈ Ism p K) (c : ℚ_[p]) {y : PadicAlgCl p} (hy : y ∈ K) :
    Reconstruction.ismLogEquiv (toRec ι) (c • y) = c • Reconstruction.ismLogEquiv (toRec ι) y :=
  congrArg Subtype.val
    (PadicSmul.map_smul_of_continuous_padic (restrict hι) (continuous_restrict hι) c ⟨y, hy⟩)

/-- The restriction of `ismLogEquiv ι` to `K` as a `ℚ_p`-linear map. -/
def linearMap (hι : ι ∈ Ism p K) : K →ₗ[ℚ_[p]] K :=
  (PadicSmul.toPadicLinearMap p (restrict hι) (continuous_restrict hι)).toLinearMap

lemma injective_linearMap (hι : ι ∈ Ism p K) : Function.Injective (linearMap hι) := fun _ _ h =>
  Subtype.ext ((Reconstruction.ismLogEquiv (toRec ι)).injective (congrArg Subtype.val h))

/-- **The restriction of `ismLogEquiv ι` to `K` as a `ℚ_p`-linear automorphism** (injective,
hence bijective, `K` being finite-dimensional). -/
def linearEquiv (hι : ι ∈ Ism p K) : K ≃ₗ[ℚ_[p]] K :=
  LinearEquiv.ofInjectiveEndo (linearMap hι) (injective_linearMap hι)

/-- **`IsmStatements.IsmLinearStatement` holds** for every `K` finite over `ℚ_p`. -/
theorem ismLinearStatement : IsmStatements.IsmLinearStatement p K :=
  fun _ hι c _ hy => ismLogEquiv_smul hι c hy

@[simp]
lemma coe_linearEquiv (hι : ι ∈ Ism p K) (y : K) :
    ((linearEquiv hι y : K) : PadicAlgCl p) = Reconstruction.ismLogEquiv (toRec ι) y := rfl

/-! ### The local data of initial Θ-data -/

section Theta

variable (D : InitialThetaData.{0}) (v : Vnon D)

/-- Step 3 for `IsmV D v`: `ismLogEquiv ι` is `ℚ_p`-linear on `L_v = ι(K_v)`. -/
theorem IsmV.ismLogEquiv_smul {ι : OxMuBar (pv D v) ≃* OxMuBar (pv D v)} (hι : ι ∈ IsmV D v)
    (c : ℚ_[pv D v]) {y : PadicAlgCl (pv D v)} (hy : y ∈ Lv D v) :
    Reconstruction.ismLogEquiv (toRec ι) (c • y) =
      c • Reconstruction.ismLogEquiv (toRec ι) y := by
  haveI := IsmNorm.finiteDimensional_Lv D v
  exact IsmLinear.ismLogEquiv_smul hι c hy

/-- The `ℚ_p`-linear automorphism of `L_v` induced by `ι ∈ IsmV D v`. -/
def IsmV.linearEquiv {ι : OxMuBar (pv D v) ≃* OxMuBar (pv D v)} (hι : ι ∈ IsmV D v) :
    Lv D v ≃ₗ[ℚ_[pv D v]] Lv D v :=
  haveI := IsmNorm.finiteDimensional_Lv D v
  IsmLinear.linearEquiv hι

end Theta

end IsmLinear

end WallEquiv

end Iut
