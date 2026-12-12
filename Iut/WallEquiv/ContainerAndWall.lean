/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.Unexplored
import Iut.WallEquiv.VcI

/-!
# The container lower bound `0 ≤ log-vol(hull(VC(I)))`, the bounded non-derivability barrier, and
# the wall for non-`ThetaShift` algorithms

Three results, all proved with no new axioms and no change to any existing definition.

## 1. The global container lower bound

`ContainerAndWall.logVol_hull_vcI_nonneg : 0 ≤ logVol D (hullOf D (vcI D))` for **every**
`InitialThetaData D` (this was "not formalised globally" in `NonDerivable.lean`).

The proof is a single place-independent principle (`LocalTheory.smul_integral_subset_leastHull`):
if `u ∈ U` for an admissible region `U`, then `u·O ⊆ hull(U)`. Indeed `hull(U) = a·O` with `U ⊆
a·O`, so `u = a·x` with `x ∈ O`, and `O` is a ring (`LocalTheory.mul_mem_integral_at`), whence
`u·O = a·(x·O) ⊆ a·O`. With `u = 1 ∈ U` this gives `0 = μ^log(O) ≤ μ^log(hull U)`.

* At a prime (all primes, tame or wild): `1 ∈ ⊗𝓘` (`R_I ⊆ ⊗𝓘`), so
  `componentVol_leastHull_tensorLogShell_nonneg`. The route through `leastHull_order` and
  `leastHull_mono` is `integral_subset_leastHull_tensorLogShell`.
* At `∞`: the inclusion `archIntegral c ⊆ archLogShell c` is **not** needed (it is true,
  `‖x‖_T ≤ 1` on `B_I`, but would need the orthogonality of the components for `archTensorInner`).
  Instead `π^{|I|} = π^{|I|}·1 ∈ archLogShell c` (`algebraMap_pi_pow_mem_archLogShell`), so
  `|I|·log π ≤ μ^log(hull 𝓘_∞)`
  (`LocalConstruct.card_mul_log_pi_le_componentVol_leastHull_archLogShell`), within
  `|I|·(log 2)/2` of the existing upper bound `|I|·log(√2·π)`
  (`componentVol_archLogShell_le_leastHull_le`).
* Globally (`ContainerAndWall.sum_card_mul_log_pi_le_logVol_hull_vcI`,
  `ContainerAndWall.logVol_hull_vcI_ge`, `ContainerAndWall.logVol_hull_vcI_pos`):
  `((ℓ* + 3)/2)·log π ≤ log-vol(hull(VC(I)))`, hence the volume is strictly positive.

## 2. The bounded non-derivability barrier

`NonDerivable.HasEstimate P C s'` states `0 ≤ P.V`, `0 < s' < P.s`, and the IUT IV
estimate `R ≤ C − s'·a`; `NonDerivable.IsBoundedPackage P := ∃ C s', HasEstimate P C s'`.
`Xi` is still equivalent to `(s − 1)·a ≤ V` (`Thm311Package.xi_iff`), `Xi → Var`
(`Thm311Package.variant_of_xi`), and `Xi`, `Var` are independent (`bounded_nonDerivability`).
The extra coupling needed is exactly a lower bound `V ≥ (s − 1)·a`: `xi_forced_iff`,
`var_forced_iff` (a lower bound `L` depending only on `ℓ` and `log q` forces `Xi`,
equivalently `Var`, iff `(s − 1)·a ≤ max L 0`), and `xi_forced_iff_linear`,
`var_forced_iff_linear` (`κ·a ≤ V` forces them iff `κ ≥ s − 1`). The estimate only gives
upper bounds (`hasEstimate_V_le`) and the consequence `(s' − 1)·a ≤ C` of `Var`
(`hasEstimate_var_imp_bound`). `hasEstimate_ofThetaData` discharges `0 ≤ V` for genuine
data from Part 1, taking the IUT IV estimate as a hypothesis.

## 3. The wall for algorithms that violate `ThetaShift`

`Wall.shiftAlg κ` is a side-independent, multiradial algorithm whose outputs have log-volume
`κ + log-vol(S)` (any `κ ≤ κ_max = R − V`, `Wall.shiftMax`). Its wall is
`−|log q| ≤ κ + V` (`wall_shiftAlg_iff`), interpolating between `SSIneq` (`κ = −s·|log q|`, the
`ThetaShift` value, `shiftAlg_thetaShift_iff`) and the variant (`κ = κ_max`). Every LGP-law shift is
at most `κ_max` (`EtaAlg.lgpLaw_shift_le`). Hence
`exists_lgpLaw_wall_iff_variant` (LGP law + `SHESides` + `Multiradial` + `IPL` + wall exists iff the
variant holds) and `exists_wall_not_thetaShift` (variant and `¬ SSIneq D` give such an algorithm
with the wall and `¬ ThetaShift`), while `not_wall_of_thetaShift_of_not_ss` shows `ThetaShift` is
exactly what ties the wall to `SSIneq D`.
-/

namespace Iut

open NumberField MeasureTheory
open scoped Pointwise

universe u

namespace LocalTheory

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {vQ : RationalPlace} {c : ι → Place K} {U : Set (Tensor K vQ c)}

lemma mul_mem_integral_at {x y : Tensor K vQ c} (hx : x ∈ integral K vQ c)
    (hy : y ∈ integral K vQ c) : x * y ∈ integral K vQ c := by
  cases vQ with
  | finite p => exact LocalConstruct.mul_mem_integral p c hx hy
  | infinite =>
    intro m
    rw [map_mul, norm_mul]
    exact mul_le_one₀ (hx m) (norm_nonneg _) (hy m)

lemma smul_integral_subset_leastHull (hU : U ∈ admissible K vQ c) {u : Tensor K vQ c}
    (hu : u ∈ U) : u • integral K vQ c ⊆ leastHull vQ c U := by
  obtain ⟨a, -, hUa, heq⟩ := exists_leastHull_eq hU
  rw [heq]
  obtain ⟨x, hx, hax⟩ := hUa hu
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨x * y, mul_mem_integral_at hx hy, ?_⟩
  change a * (x * y) = u * y
  rw [← mul_assoc]
  change a * x = u at hax
  rw [hax]

lemma componentVol_smul_integral_le_leastHull (hU : U ∈ admissible K vQ c) {u : Tensor K vQ c}
    (hu : u ∈ U) (hunit : IsUnit u) :
    componentVol K vQ c (u • integral K vQ c) ≤ componentVol K vQ c (leastHull vQ c U) :=
  LocalConstruct.componentVol_le_of_subset (smul_integral_subset_leastHull hU hu)
    (LocalConstruct.haar_smul_integralAt_pos hunit)
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible hU))

lemma componentVol_leastHull_nonneg_of_one_mem (hU : U ∈ admissible K vQ c)
    (h1 : (1 : Tensor K vQ c) ∈ U) : 0 ≤ componentVol K vQ c (leastHull vQ c U) := by
  have h := componentVol_smul_integral_le_leastHull hU h1 isUnit_one
  rwa [one_smul, componentVol_integral] at h

end LocalTheory

namespace LocalConstruct

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι] (c : ι → Place K)

lemma archTensorInner_one : archTensorInner c (1 : Tensor K .infinite c) 1 = 1 := by
  have h : archTensorInner c (1 : Tensor K .infinite c) 1 = (∏ j, archAbs (c j) 1) ^ 2 :=
    archTensorInner_self_tprod c 1
  simp [h, archAbs_one]

lemma one_mem_archLogShell : (1 : Tensor K .infinite c) ∈ archLogShell c :=
  archLogShellSet_subset_archLogShell c (one_mem_archLogShellSet c)

lemma algebraMap_pi_pow_mem_archLogShell :
    algebraMap ℝ (Tensor K .infinite c) (Real.pi ^ Fintype.card ι) ∈ archLogShell c := by
  rw [mem_archLogShell, Algebra.algebraMap_eq_smul_one]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [archTensorInner_one c]
  exact le_of_eq (by ring)

theorem card_mul_log_pi_le_componentVol_leastHull_archLogShell :
    Fintype.card ι * Real.log Real.pi ≤
      LocalTheory.componentVol K .infinite c
        (LocalTheory.leastHull .infinite c (archLogShell c)) := by
  have hunit : IsUnit (algebraMap ℝ (Tensor K .infinite c) (Real.pi ^ Fintype.card ι)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ Real.pi_pos.ne')).map (algebraMap ℝ _)
  have h := LocalTheory.componentVol_smul_integral_le_leastHull (archLogShell_admissible c)
    (algebraMap_pi_pow_mem_archLogShell c) hunit
  rw [LocalTheory.componentVol_arch_scale K c _ (pow_pos Real.pi_pos _), Real.log_pow] at h
  exact h

end LocalConstruct

namespace WallEquiv

open Wall LocalTheory

noncomputable section

namespace ContainerAndWall

/-- At a prime, `(R_I)^∼ ⊆ hull(⊗𝓘)`, through `R_I ⊆ ⊗𝓘`, `hull(R_I) = (R_I)^∼` and the
monotonicity of the hull. -/
theorem integral_subset_leastHull_tensorLogShell {K : Type u} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (p : Nat.Primes) (c : ι → Place K) :
    LocalConstruct.integralAt (.finite p) c ⊆
      LocalTheory.leastHull (.finite p) c (LocalConstruct.tensorLogShell p c) := by
  rw [← LocalConstruct.leastHull_order]
  exact LocalTheory.leastHull_mono (LocalConstruct.order_subset_tensorLogShell p c)
    (LocalTheory.shell_admissible p c)

theorem componentVol_leastHull_tensorLogShell_nonneg {K : Type u} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (p : Nat.Primes) (c : ι → Place K) :
    0 ≤ LocalTheory.componentVol K (.finite p) c
      (LocalTheory.leastHull (.finite p) c (LocalConstruct.tensorLogShell p c)) := by
  have h := LocalConstruct.componentVol_le_of_subset
    (integral_subset_leastHull_tensorLogShell p c)
    (LocalConstruct.haar_integralAt_pos)
    (LocalConstruct.admissible_haar_lt_top
      (LocalTheory.leastHull_admissible (LocalTheory.shell_admissible p c)))
  rwa [LocalConstruct.componentVol_integral] at h

theorem componentVol_leastHull_vcIComp_nonneg (D : InitialThetaData.{0}) (i : Fin (nC D))
    (vQ : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod vQ) :
    0 ≤ LocalTheory.componentVol D.Kt vQ (LocalTheory.tuple D.placeSect vQ c)
      (LocalTheory.leastHull vQ (LocalTheory.tuple D.placeSect vQ c) (vcIComp D i vQ c)) := by
  rcases vQ with p | _
  · exact componentVol_leastHull_tensorLogShell_nonneg p _
  · exact le_trans
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Real.pi_gt_three])))
      (LocalConstruct.card_mul_log_pi_le_componentVol_leastHull_archLogShell _)

variable (D : InitialThetaData.{0})

theorem hullPacket_nonneg (i : Fin (nC D)) (vQ : RationalPlace) : 0 ≤ hullPacket D i vQ :=
  Finset.sum_nonneg fun c _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    (componentVol_leastHull_vcIComp_nonneg D i vQ c)

/-- **The archimedean lower bound**: `|I_i|·log π ≤ ∑_c w_c·μ^log(hull 𝓘_{∞,c})`. -/
theorem card_mul_log_pi_le_hullPacket_infinite (i : Fin (nC D)) :
    (Fintype.card (InitialThetaData.Lab (nC D) i) : ℝ) * Real.log Real.pi ≤
      hullPacket D i .infinite := by
  have hw : ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod .infinite,
      tupleWeight .infinite c = 1 := sum_tupleWeight D.placeSect (nC D) i .infinite
  calc (Fintype.card (InitialThetaData.Lab (nC D) i) : ℝ) * Real.log Real.pi
      = ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod .infinite,
        tupleWeight .infinite c *
          (Fintype.card (InitialThetaData.Lab (nC D) i) * Real.log Real.pi) := by
        rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ hullPacket D i .infinite := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
        exact LocalConstruct.card_mul_log_pi_le_componentVol_leastHull_archLogShell _

theorem finsum_hullPacket_nonneg (i : Fin (nC D)) : 0 ≤ ∑ᶠ vQ, hullPacket D i vQ :=
  finsum_nonneg fun vQ => hullPacket_nonneg D i vQ

/-- **The global container lower bound** `0 ≤ log-vol(hull(VC(I)))` for every genuine
`InitialThetaData D`. -/
theorem logVol_hull_vcI_nonneg : 0 ≤ logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq]
  exact div_nonneg (Finset.sum_nonneg fun i _ => finsum_hullPacket_nonneg D i)
    (Nat.cast_nonneg _)

theorem hullPacket_infinite_le_finsum (i : Fin (nC D)) :
    hullPacket D i .infinite ≤ ∑ᶠ vQ, hullPacket D i vQ :=
  single_le_finsum _ (finite_support_hullPacket D i) fun vQ => hullPacket_nonneg D i vQ

/-- **The global lower bound**:
`(1/ℓ*)·∑_i |I_i|·log π ≤ log-vol(hull(VC(I)))`. -/
theorem sum_card_mul_log_pi_le_logVol_hull_vcI :
    (∑ i : Fin (nC D), (Fintype.card (InitialThetaData.Lab (nC D) i) : ℝ) * Real.log Real.pi) /
        nC D ≤ logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    (card_mul_log_pi_le_hullPacket_infinite D i).trans (hullPacket_infinite_le_finsum D i))
    (Nat.cast_nonneg _)

theorem card_lab (i : Fin (nC D)) :
    Fintype.card (InitialThetaData.Lab (nC D) i) = (i : ℕ) + 2 := by
  have h := Procession.standard_capsule_card (nC D) i
  unfold Capsule.card at h
  change Fintype.card ↥(((Procession.standard (nC D)).capsule i).labels) = _
  rw [Fintype.card_coe]
  exact h

theorem sum_card_lab : ∑ i : Fin (nC D), (Fintype.card (InitialThetaData.Lab (nC D) i) : ℝ) =
    (nC D : ℝ) * ((nC D : ℝ) + 3) / 2 := by
  simp_rw [card_lab]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 2)) (nC D)]
  induction nC D with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The global lower bound in closed form**: with `ℓ* = nC D`,
`((ℓ* + 3)/2)·log π ≤ log-vol(hull(VC(I)))`, hence `0 < log-vol(hull(VC(I)))`. -/
theorem logVol_hull_vcI_ge : (((nC D : ℝ) + 3) / 2) * Real.log Real.pi ≤
    logVol D (hullOf D (vcI D)) := by
  refine le_trans (le_of_eq ?_) (sum_card_mul_log_pi_le_logVol_hull_vcI D)
  rw [← Finset.sum_mul, sum_card_lab]
  have : (nC D : ℝ) ≠ 0 := by exact_mod_cast (nC_pos D).ne'
  field_simp

theorem logVol_hull_vcI_pos : 0 < logVol D (hullOf D (vcI D)) :=
  lt_of_lt_of_le (by
    have := Real.log_pos (show (1 : ℝ) < Real.pi by linarith [Real.pi_gt_three])
    positivity) (logVol_hull_vcI_ge D)

end ContainerAndWall

end

namespace NonDerivable

open Wall LogLink Thm311Package

noncomputable section

/-- **The bounded estimate predicate on `Thm311Package`**: `0 ≤ V` together with the IUT IV
estimate `R ≤ C − s'·a` for `0 < s' < s`. Expressed as a `Prop`-valued `def` so no new
`Prop`-field structure is introduced. -/
def HasEstimate (P : Thm311Package) (C s' : ℝ) : Prop :=
  0 ≤ P.V ∧ 0 < s' ∧ s' < P.s ∧ P.R ≤ C - s' * P.a

/-- `P` satisfies `0 ≤ V` and an IUT IV-style upper estimate `R ≤ C − s'·a` with `0 < s' < s`. -/
def IsBoundedPackage (P : Thm311Package) : Prop :=
  ∃ C s' : ℝ, HasEstimate P C s'

lemma hasEstimate_V_le {P : Thm311Package} {C s' : ℝ} (hB : HasEstimate P C s') :
    P.V ≤ C + (P.s - s') * P.a := by
  have h1 := P.V_sub_le_R
  have h2 := hB.2.2.2
  have h3 := hB.2.2.1
  nlinarith

lemma hasEstimate_var_imp_bound {P : Thm311Package} {C s' : ℝ} (hB : HasEstimate P C s')
    (h : P.Var) : (s' - 1) * P.a ≤ C := by
  have h1 : -P.a ≤ P.R := h
  have h2 := hB.2.2.2
  linarith

lemma hasEstimate_xi_imp_bound {P : Thm311Package} {C s' : ℝ} (hB : HasEstimate P C s')
    (h : P.Xi) : (s' - 1) * P.a ≤ C :=
  hasEstimate_var_imp_bound hB (P.variant_of_xi h)

/-! ### The bounded family -/

lemma ell_pos_real {ell : ℕ} (hp : ell.Prime) : (0 : ℝ) < ell := by exact_mod_cast hp.pos

lemma a_pos_family {ell : ℕ} (hp : ell.Prime) {logQ : ℝ} (hq : 0 < logQ) :
    0 < logQ / (2 * ell) :=
  div_pos hq (by have := ell_pos_real hp; linarith)

lemma one_lt_s_family {ell : ℕ} (h5 : 5 ≤ ell) : 1 < sFactor ((ell - 1) / 2) :=
  one_lt_sFactor (by omega)

/-- **The bounded packages with prescribed numbers**: `family` together with proof of
`HasEstimate`. -/
lemma family_hasEstimate (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V R C s' : ℝ) (hV : 0 ≤ V)
    (hVR : V - sFactor ((ell - 1) / 2) * (logQ / (2 * ell)) ≤ R)
    (hRC : R ≤ C - s' * (logQ / (2 * ell))) (hs'0 : 0 < s')
    (hs's : s' < sFactor ((ell - 1) / 2)) :
    HasEstimate (family ell hp h5 logQ hq V R hVR) C s' :=
  ⟨hV, hs'0, hs's, hRC⟩

/-- **The extremal package below the Scholze–Stix threshold**: for `0 ≤ V`, `family` with
`R = V`, `C = V + a`, `s' = 1`. -/
def diagPackage (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) : Thm311Package :=
  family ell hp h5 logQ hq V V
    (by have := a_pos_family hp hq
        have := one_lt_s_family h5
        nlinarith)

lemma diagPackage_isBounded (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) (hV : 0 ≤ V) : IsBoundedPackage (diagPackage ell hp h5 logQ hq V) := by
  refine ⟨V + logQ / (2 * ell), 1, hV, one_pos, one_lt_s_family h5, ?_⟩
  change V ≤ V + logQ / (2 * ell) - 1 * (logQ / (2 * ell))
  linarith

theorem diagPackage_xi_iff (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) :
    (diagPackage ell hp h5 logQ hq V).Xi ↔
      (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) ≤ V :=
  (diagPackage ell hp h5 logQ hq V).xi_iff

theorem diagPackage_var (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) (hV : 0 ≤ V) : (diagPackage ell hp h5 logQ hq V).Var := by
  have := a_pos_family hp hq
  change -(logQ / (2 * ell)) ≤ V
  linarith

/-- **The package at the bottom of the allowed `R`**: `R = V − s·a` (the only lower bound for `R`
in a package), `C = V − (s − 1)·a`, `s' = 1`. -/
def lowPackage (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) : Thm311Package :=
  family ell hp h5 logQ hq V (V - sFactor ((ell - 1) / 2) * (logQ / (2 * ell))) le_rfl

lemma lowPackage_isBounded (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) (hV : 0 ≤ V) : IsBoundedPackage (lowPackage ell hp h5 logQ hq V) := by
  refine ⟨V - (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)), 1,
    hV, one_pos, one_lt_s_family h5, ?_⟩
  change V - sFactor ((ell - 1) / 2) * (logQ / (2 * ell)) ≤
    V - (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) - 1 * (logQ / (2 * ell))
  linarith

theorem lowPackage_xi_iff (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) :
    (lowPackage ell hp h5 logQ hq V).Xi ↔
      (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) ≤ V :=
  (lowPackage ell hp h5 logQ hq V).xi_iff

theorem lowPackage_var_iff (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (V : ℝ) :
    (lowPackage ell hp h5 logQ hq V).Var ↔
      (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) ≤ V := by
  change -(logQ / (2 * ell)) ≤ V - sFactor ((ell - 1) / 2) * (logQ / (2 * ell)) ↔ _
  constructor <;> intro h <;> linarith

/-! ### Independence of `Xi` and `Var` from the bounded package -/

theorem exists_bounded_not_xi_var :
    ∃ P : Thm311Package, IsBoundedPackage P ∧ ¬ P.Xi ∧ P.Var := by
  have hs : sFactor ((7 - 1) / 2) = 14 / 3 := by rw [sFactor_eq (by norm_num)]; norm_num
  refine ⟨diagPackage 7 (by norm_num) (by norm_num) 14 (by norm_num) 1,
    diagPackage_isBounded _ _ _ _ _ _ zero_le_one, ?_, diagPackage_var _ _ _ _ _ _ zero_le_one⟩
  rw [diagPackage_xi_iff, hs]
  norm_num

theorem exists_bounded_not_var : ∃ P : Thm311Package, IsBoundedPackage P ∧ ¬ P.Var := by
  have hs : sFactor ((7 - 1) / 2) = 14 / 3 := by rw [sFactor_eq (by norm_num)]; norm_num
  refine ⟨lowPackage 7 (by norm_num) (by norm_num) 14 (by norm_num) 0,
    lowPackage_isBounded _ _ _ _ _ _ le_rfl, fun h => ?_⟩
  rw [lowPackage_var_iff, hs] at h
  norm_num at h

theorem exists_bounded_xi_var : ∃ P : Thm311Package, IsBoundedPackage P ∧ P.Xi ∧ P.Var := by
  have hs : sFactor ((7 - 1) / 2) = 14 / 3 := by rw [sFactor_eq (by norm_num)]; norm_num
  refine ⟨diagPackage 7 (by norm_num) (by norm_num) 14 (by norm_num) 4,
    diagPackage_isBounded _ _ _ _ _ _ (by norm_num), ?_,
    diagPackage_var _ _ _ _ _ _ (by norm_num)⟩
  rw [diagPackage_xi_iff, hs]
  norm_num

theorem not_forall_bounded_xi : ¬ ∀ P : Thm311Package, IsBoundedPackage P → P.Xi := fun h =>
  exists_bounded_not_xi_var.elim fun P hP => hP.2.1 (h P hP.1)

theorem not_forall_bounded_var : ¬ ∀ P : Thm311Package, IsBoundedPackage P → P.Var := fun h =>
  exists_bounded_not_var.elim fun P hP => hP.2 (h P hP.1)

theorem not_forall_bounded_not_xi : ¬ ∀ P : Thm311Package, IsBoundedPackage P → ¬ P.Xi := fun h =>
  exists_bounded_xi_var.elim fun P hP => h P hP.1 hP.2.1

/-- **Non-derivability survives `0 ≤ V` and the IUT IV estimate with `s' < s`**: `Xi` and `Var`
are independent of `IsBoundedPackage`; `Xi → Var` is the only implication. -/
theorem bounded_nonDerivability :
    (∀ P : Thm311Package, P.Xi → P.Var) ∧
    (∀ P : Thm311Package, P.Xi ↔ (P.s - 1) * P.a ≤ P.V) ∧
    (¬ ∀ P : Thm311Package, IsBoundedPackage P → P.Xi) ∧
    (¬ ∀ P : Thm311Package, IsBoundedPackage P → P.Var) ∧
    (¬ ∀ P : Thm311Package, IsBoundedPackage P → ¬ P.Xi) ∧
    (∃ P : Thm311Package, IsBoundedPackage P ∧ P.Xi ∧ P.Var) ∧
    (∃ P : Thm311Package, IsBoundedPackage P ∧ P.Var ∧ ¬ P.Xi) :=
  ⟨fun P => P.variant_of_xi, fun P => P.xi_iff, not_forall_bounded_xi, not_forall_bounded_var,
    not_forall_bounded_not_xi, exists_bounded_xi_var,
    exists_bounded_not_xi_var.elim fun P hP => ⟨P, hP.1, hP.2.2, hP.2.1⟩⟩

/-! ### The coupling between `V` and `a` that would be needed -/

/-- **A lower bound `L ≤ V` on the container volume (depending only on `ℓ` and `log q`) forces
Step (xi) iff `L⁺ := max L 0` already reaches the Scholze–Stix threshold `(s − 1)·a`.** -/
theorem xi_forced_iff (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (L : ℝ) :
    (∀ P : Thm311Package, IsBoundedPackage P → P.ell = ell → P.logQ = logQ → L ≤ P.V → P.Xi) ↔
      (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) ≤ max L 0 := by
  constructor
  · intro h
    have := (lowPackage_xi_iff ell hp h5 logQ hq (max L 0)).mp
      (h _ (lowPackage_isBounded ell hp h5 logQ hq (max L 0) (le_max_right _ _))
        rfl rfl (le_max_left _ _))
    exact this
  · intro h P hB hell hlog hL
    obtain ⟨_, _, hV0, -⟩ := hB
    have hs : P.s = sFactor ((ell - 1) / 2) := by
      unfold Thm311Package.s Thm311Package.ellStar
      rw [hell]
    have ha : P.a = logQ / (2 * ell) := by rw [P.a_eq, hell, hlog]
    rw [P.xi_iff, Thm311Package.SS, hs, ha]
    exact h.trans (max_le hL hV0)

/-- The same threshold governs `Var`: a lower bound on `V` forces `−a ≤ R` iff it forces Step
(xi) (`R` is bounded below only through `V − s·a ≤ R`). -/
theorem var_forced_iff (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ) (hq : 0 < logQ)
    (L : ℝ) :
    (∀ P : Thm311Package, IsBoundedPackage P →
        P.ell = ell → P.logQ = logQ → L ≤ P.V → P.Var) ↔
      (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) ≤ max L 0 := by
  constructor
  · intro h
    exact (lowPackage_var_iff ell hp h5 logQ hq (max L 0)).mp
      (h _ (lowPackage_isBounded ell hp h5 logQ hq (max L 0) (le_max_right _ _))
        rfl rfl (le_max_left _ _))
  · intro h P hB hell hlog hL
    exact P.variant_of_xi ((xi_forced_iff ell hp h5 logQ hq L).mpr h P hB hell hlog hL)

lemma threshold_le_max_iff {ell : ℕ} (hp : ell.Prime) (h5 : 5 ≤ ell) {logQ : ℝ}
    (hq : 0 < logQ) (κ : ℝ) :
    (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) ≤ max (κ * (logQ / (2 * ell))) 0 ↔
      sFactor ((ell - 1) / 2) - 1 ≤ κ := by
  have ha := a_pos_family hp hq
  have hs := one_lt_s_family h5
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : κ * (logQ / (2 * ell)) < (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) :=
      mul_lt_mul_of_pos_right hlt ha
    have h2 : 0 < (sFactor ((ell - 1) / 2) - 1) * (logQ / (2 * ell)) :=
      mul_pos (by linarith) ha
    rw [max_def] at h
    split_ifs at h <;> linarith
  · intro h
    exact (mul_le_mul_of_nonneg_right h ha.le).trans (le_max_left _ _)

/-- **A linear coupling `κ·a ≤ V` forces Step (xi) iff `κ ≥ s − 1`.** -/
theorem xi_forced_iff_linear (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ)
    (hq : 0 < logQ) (κ : ℝ) :
    (∀ P : Thm311Package, IsBoundedPackage P → P.ell = ell → P.logQ = logQ →
        κ * (logQ / (2 * ell)) ≤ P.V → P.Xi) ↔ sFactor ((ell - 1) / 2) - 1 ≤ κ := by
  rw [xi_forced_iff ell hp h5 logQ hq, threshold_le_max_iff hp h5 hq]

/-- **A linear coupling `κ·a ≤ V` forces `Var` iff `κ ≥ s − 1`.** -/
theorem var_forced_iff_linear (ell : ℕ) (hp : ell.Prime) (h5 : 5 ≤ ell) (logQ : ℝ)
    (hq : 0 < logQ) (κ : ℝ) :
    (∀ P : Thm311Package, IsBoundedPackage P → P.ell = ell → P.logQ = logQ →
        κ * (logQ / (2 * ell)) ≤ P.V → P.Var) ↔ sFactor ((ell - 1) / 2) - 1 ≤ κ := by
  rw [var_forced_iff ell hp h5 logQ hq, threshold_le_max_iff hp h5 hq]

/-! ### Genuine data -/

/-- **The bounded estimate holds for a log-theta-lattice over genuine initial Θ-data**, given the
IUT IV estimate `R ≤ C − s'·a` (a hypothesis: `LocalEstimate`) with `0 < s' < s`. The condition
`0 ≤ V` is proved unconditionally (`ContainerAndWall.logVol_hull_vcI_nonneg`). -/
theorem hasEstimate_ofThetaData (D : InitialThetaData.{0}) {L : LogThetaLattice D}
    (K : LatticeKummer L) (C s' : ℝ) (hs'0 : 0 < s')
    (hs's : s' < sFactor ((D.ℓ - 1) / 2))
    (hR : (concreteVariantData D).rhsData.rhs ≤ C - s' * D.qPilot.absLogQ) :
    HasEstimate (NonDerivable.ofThetaData D K) C s' :=
  ⟨ContainerAndWall.logVol_hull_vcI_nonneg D, hs'0, hs's, hR⟩

theorem isBoundedPackage_ofThetaData (D : InitialThetaData.{0}) {L : LogThetaLattice D}
    (K : LatticeKummer L) (C s' : ℝ) (hs'0 : 0 < s')
    (hs's : s' < sFactor ((D.ℓ - 1) / 2))
    (hR : (concreteVariantData D).rhsData.rhs ≤ C - s' * D.qPilot.absLogQ) :
    IsBoundedPackage (NonDerivable.ofThetaData D K) :=
  ⟨C, s', hasEstimate_ofThetaData D K C s' hs'0 hs's hR⟩

end

end NonDerivable

end WallEquiv

namespace Wall

noncomputable section

variable (D : InitialThetaData.{0})

/-- **The largest identified-copies-type shift**: `κ_max = −|log Θ| − log-vol(hull(VC(I)))`
(`R − V`). -/
def shiftMax : ℝ := (concreteVariantData D).rhsData.rhs - logVol D (hullOf D (vcI D))

theorem neg_s_mul_a_le_shiftMax : -(sFactor (nC D) * D.qPilot.absLogQ) ≤ shiftMax D := by
  have := WallEquiv.gap_nonneg D
  rw [WallEquiv.gap_eq_rhs_add] at this
  unfold shiftMax
  linarith

theorem shiftMax_add_V : shiftMax D + logVol D (hullOf D (vcI D)) =
    (concreteVariantData D).rhsData.rhs := by
  unfold shiftMax
  ring

theorem exists_out_of_shift (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) (S : Ind3 D) :
    ∃ U : Region D, IsAdelic D U ∧ InHullOfImage D U ∧ logVol D U = κ + logVol D S.1 :=
  (exists_adelic_iff D _).mpr (by have := logVol_le_vcI D S; linarith)

/-- **The side-independent algorithm with outputs of log-volume `κ + log-vol(S)`**: every output
is an adelic region in the hull of a single (Ind1)-image of the Θ-pilot region of that
log-volume. -/
def shiftAlg (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) : EtaAlg D where
  model _ := trivialGM
  Side := Unit
  side_nonempty := ⟨()⟩
  etUnit _ := trivialEtUnit _
  out _ S := (exists_out_of_shift D κ hκ S).choose
  ind12_acts_on_S _ _ := ⟨Equiv.refl _, fun _ => rfl⟩
  etUnitOnly := ⟨fun _ S => (exists_out_of_shift D κ hκ S).choose, fun _ _ => rfl⟩
  realisation _ S :=
    ⟨(exists_out_of_shift D κ hκ S).choose_spec.1,
      (exists_out_of_shift D κ hκ S).choose_spec.2.1⟩

variable {D}

theorem logVol_out_shiftAlg {κ : ℝ}
    {hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs}
    {B : (shiftAlg D κ hκ).BPSA} {h : (shiftAlg D κ hκ).Side}
    (ι : (shiftAlg D κ hκ).Choice B h) (S : Ind3 D) :
    logVol D ((shiftAlg D κ hκ).out ι S) = κ + logVol D S.1 :=
  (exists_out_of_shift D κ hκ S).choose_spec.2.2

theorem shiftAlg_lgpLaw (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    (shiftAlg D κ hκ).LGPLaw := fun _ => ⟨κ, fun S => logVol_out_shiftAlg _ S⟩

theorem shiftAlg_sheSides (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    (shiftAlg D κ hκ).SHESides :=
  (shiftAlg D κ hκ).sheSides_iff.mpr
    ⟨fun S => (exists_out_of_shift D κ hκ S).choose, fun _ _ _ _ => rfl⟩

theorem shiftAlg_multiradial (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    (shiftAlg D κ hκ).Multiradial := fun _ _ => ⟨Equiv.refl _, fun _ => rfl⟩

/-- **The wall of `shiftAlg κ` is `−|log q| ≤ κ + log-vol(hull(VC(I)))`**: as `κ` runs from
`−s·|log q|` (Scholze–Stix) to `κ_max = R − V` (the variant) the wall interpolates between
`SSIneq D` and `Corollary312Variant`. -/
theorem wall_shiftAlg_iff (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    Wall D (shiftAlg D κ hκ) ↔ -D.qPilot.absLogQ ≤ κ + logVol D (hullOf D (vcI D)) := by
  rw [(shiftAlg D κ hκ).wall_iff_of_lgpLaw (fun _ => κ) (fun _ S => logVol_out_shiftAlg _ S)]
  have hlhs : (concreteVariantData D).qPilot.lhs = -D.qPilot.absLogQ := rfl
  rw [hlhs]
  constructor
  · intro h
    obtain ⟨_, h⟩ := h () ()
    linarith
  · intro h _ _
    exact ⟨((shiftAlg D κ hκ).nonempty_choice () ()).some, by linarith⟩

theorem shiftAlg_thetaShift_iff (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    (shiftAlg D κ hκ).ThetaShift ↔ κ = -(sFactor (nC D) * D.qPilot.absLogQ) := by
  constructor
  · intro h
    have h1 := h (B := (shiftAlg D κ hκ).thetaBPS ())
      (BPS.Iso.refl ((shiftAlg D κ hκ).thetaBPS ())) (Ind3.top D)
    rw [logVol_out_shiftAlg] at h1
    linarith
  · rintro rfl _ _ ι S
    exact logVol_out_shiftAlg ι S

/-- **Every LGP-law algorithm has shift at most `κ_max = R − V`** (its outputs lie in the hull
of the Θ-pilot region). -/
theorem EtaAlg.lgpLaw_shift_le (A : EtaAlg D) {B : A.BPSA} {h : A.Side} (ι : A.Choice B h)
    {κ : ℝ} (hκ : ∀ S : Ind3 D, logVol D (A.out ι S) = κ + logVol D S.1) : κ ≤ shiftMax D := by
  have h1 := logVol_le_rhs D (A.realisation ι (Ind3.top D)).1 (A.realisation ι (Ind3.top D)).2
  rw [hκ] at h1
  unfold shiftMax
  change κ + logVol D (hullOf D (vcI D)) ≤ _ at h1
  linarith

/-- **LGP-law, side-independent, multiradial algorithms realise the variant**: the existence of
such an algorithm satisfying the wall is equivalent to `Corollary312Variant`, whatever the
Scholze–Stix inequality does. -/
theorem exists_lgpLaw_wall_iff_variant :
    (∃ A : EtaAlg D, A.LGPLaw ∧ A.SHESides ∧ A.Multiradial ∧ A.IPL ∧ Wall D A) ↔
      Corollary312Variant (concreteVariantData D) := by
  constructor
  · rintro ⟨A, -, -, -, -, hW⟩
    exact variant_of_wall A hW
  · intro hV
    have hκ := (shiftMax_add_V D).le
    refine ⟨shiftAlg D (shiftMax D) hκ, shiftAlg_lgpLaw _ hκ, shiftAlg_sheSides _ hκ,
      shiftAlg_multiradial _ hκ, EtaAlg.ipl _, ?_⟩
    rw [wall_shiftAlg_iff, shiftMax_add_V]
    exact hV

/-- **Separation of the wall from the Scholze–Stix inequality**: if the variant holds and the
Scholze–Stix inequality fails, an algorithm with the LGP law (shift `κ_max > −s·|log q|`),
two-sided SHE, multiradiality and IPL satisfies the wall, and (necessarily) not
`ThetaShift`. -/
theorem exists_wall_not_thetaShift (hV : Corollary312Variant (concreteVariantData D))
    (hS : ¬ SSIneq D) :
    ∃ A : EtaAlg D, A.LGPLaw ∧ A.SHESides ∧ A.Multiradial ∧ A.IPL ∧ Wall D A ∧
      ¬ A.ThetaShift ∧ ¬ SSIneq D := by
  have hκ := (shiftMax_add_V D).le
  refine ⟨shiftAlg D (shiftMax D) hκ, shiftAlg_lgpLaw _ hκ, shiftAlg_sheSides _ hκ,
    shiftAlg_multiradial _ hκ, EtaAlg.ipl _, ?_, ?_, hS⟩
  · rw [wall_shiftAlg_iff, shiftMax_add_V]
    exact hV
  · intro hT
    rw [shiftAlg_thetaShift_iff] at hT
    apply hS
    refine (WallEquiv.ss_iff_variant_of_gap_eq_zero D ?_).mpr hV
    rw [WallEquiv.gap_eq_rhs_add]
    unfold shiftMax at hT
    linarith

/-- **`ThetaShift` forces the Scholze–Stix inequality**: no `ThetaShift` algorithm satisfies the
wall when `SSIneq D` fails. -/
theorem not_wall_of_thetaShift_of_not_ss (A : EtaAlg D) (hT : A.ThetaShift) (hS : ¬ SSIneq D) :
    ¬ Wall D A := fun hW => hS ((A.wall_iff_ss_of_thetaShift fun ι S => hT ι S).mp hW)

end

end Wall

end Iut
