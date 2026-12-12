/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.ContainerAndWall
import Iut.WallEquiv.Ind2Orbit
import Iut.WallEquiv.Ind2Tiers

/-!
# Consequences of `Δ(D) > 0` for the other research modules

Nothing here proves `Wall`, `SSIneq` or `Cor312VariantHolds`. `Ind2Orbit.lean` proves
`gap_pos : 0 < gap D` for every genuine initial Θ-datum, with the (Ind2)-indeterminacy
`tensorAut` of `Gap.lean`. This file records what that positivity does to the statements of
`Unexplored.lean`, `Ind2Tiers.lean` and `ContainerAndWall.lean`.

* **Vacuous hypotheses.** The hypotheses of `ss_iff_variant_of_ind2Term` (`Gap.lean`) and of
  `ss_iff_variant_of_scalarScale` (`Unexplored.lean`) never hold for a genuine `D`
  (`not_forall_ind2Term_eq_zero_of_bad`, `not_forall_scalarScale_of_bad`). Pointwise, the scaling
  element is never a rational scalar at a bad place of the distinguished label
  (`not_scalarScale_of_isBadK`). So the central-scalar route of `Unexplored.lean` cannot close
  the gap between (Var) and (SS).
* **(SS) forces (Var) strictly**: `ss_imp_variant_lt`.
* **The tier separation is strict**: `gapField_lt_gap`, `gapFieldUnit_lt_gap` (the gap for the
  factorwise field automorphisms, with or without `ℤ_p^×`-scalars, is `0`, strictly below
  `Δ(D)`), and
  `exists_tensorAut_not_fieldUnitAut` (an escaping automorphism in `tensorAut ∖ fieldUnitAut`
  always exists).
* **The `shiftAlg` interpolation is nondegenerate**: `shiftMax_eq_gap_sub`
  (`κ_max = Δ(D) − s·|log q|`), `neg_s_mul_a_lt_shiftMax`. The algorithm
  `shiftAlg D (shiftMax D)` that realizes the variant is never `ThetaShift`
  (`not_thetaShift_shiftAlg_shiftMax`), so `exists_lgpLaw_wall_not_thetaShift_iff_variant`
  removes the hypothesis `¬ SSIneq D` from `exists_wall_not_thetaShift`. Every `shiftAlg` is a
  set-theoretic transport (`shiftAlg_setTransport`), i.e. violates (C9) APT
  (`not_apt_shiftAlg`).
* **The container bounds the window**: `gap_add_logVol_hull_vcI`, `gap_lt_rhs_add`
  (`0 < Δ(D) < −|log Θ| + s·|log q|`, from `ContainerAndWall.logVol_hull_vcI_pos`), and the
  conjunction `summary`.

The positivity is a statement about `tensorAut`, the project's deliberate enlargement of the
(Ind2)-indeterminacy (`IndAut.lean`); see the honesty note of `Ind2Orbit.lean`.
-/

namespace Iut

namespace WallEquiv

namespace Synthesis

open Wall NumberField
open scoped Pointwise

variable (D : InitialThetaData.{0})

theorem gap_ne_zero : gap D ≠ 0 := (gap_pos (D := D)).ne'

/-- **The hypothesis of `ss_iff_variant_of_ind2Term` never holds for genuine data**: some
(Ind2)-term at a bad residue characteristic is nonzero. -/
theorem not_forall_ind2Term_eq_zero_of_bad :
    ¬ ∀ (i : Fin (nC D)) (p : Nat.Primes) c, (p : ℕ) ∈ D.badChars → ind2Term D i p c = 0 :=
  fun h => gap_ne_zero D (gap_eq_zero_of_ind2Term D h)

/-- **At a bad place of the distinguished label the scaling element is not a rational scalar**:
`ScalarScale` would give `ind2Term = 0` (`ind2Term_eq_zero_of_scalarScale`), while
`ind2Term > 0` there (`ind2Term_pos_of_isBadK`). -/
theorem not_scalarScale_of_isBadK (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : IsBadK D (ind2Place D i p c)) : ¬ ScalarScale D i p c := fun h =>
  (ind2Term_pos_of_isBadK i p c hbad).ne' (ind2Term_eq_zero_of_scalarScale D i p c h)

/-- **The hypothesis of `ss_iff_variant_of_scalarScale` never holds for genuine data.** -/
theorem not_forall_scalarScale_of_bad :
    ¬ ∀ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
        (p : ℕ) ∈ D.badChars → ScalarScale D i p c := fun h =>
  not_forall_ind2Term_eq_zero_of_bad D fun i p c hp =>
    ind2Term_eq_zero_of_scalarScale D i p c (h i p c hp)

/-- **(SS) forces (Var) strictly**: `SSIneq D → −|log q| < −|log Θ|`, since
`SSIneq D ↔ −|log q| ≤ −|log Θ| − Δ(D)` and `Δ(D) > 0`. -/
theorem ss_imp_variant_lt (h : SSIneq D) :
    -D.qPilot.absLogQ < (concreteVariantData D).rhsData.rhs :=
  ((ss_iff_le_rhs_sub_gap D).mp h).trans_lt (sub_lt_self _ (gap_pos (D := D)))

/-- **The field gap is strictly below the gap**: `gapField D = 0 < Δ(D)`. -/
theorem gapField_lt_gap : Ind2Tiers.gapField D < gap D := by
  rw [Ind2Tiers.gapField_eq_zero]
  exact gap_pos

/-- **The mixed tier `ℤ_p^×`-scalars ∘ field automorphisms has a strictly smaller gap than
`tensorAut`.** -/
theorem gapFieldUnit_lt_gap :
    Ind2Tiers.gapWith D (Ind2Tiers.fieldUnitAutFamily D.Kt) <
      Ind2Tiers.gapWith D (Ind2Tiers.tensorAutFamily D.Kt) := by
  rw [Ind2Tiers.gapFieldUnit_eq_zero, Ind2Tiers.gapWith_tensorAutFamily]
  exact gap_pos

/-- **An escaping (Ind2)-automorphism outside the small tiers always exists**: the hypothesis
`gap D ≠ 0` of `Ind2Tiers.exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero` is `gap_pos`. -/
theorem exists_tensorAut_not_fieldUnitAut :
    ∃ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
      (φ : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
        LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)),
      φ ∈ LocalConstruct.tensorAut p (LocalTheory.tuple D.placeSect _ c) ∧
        φ ∉ Ind2Tiers.fieldUnitAut p (LocalTheory.tuple D.placeSect _ c) ∧
        ¬ φ '' (D.scaleElt (nC D) i p c •
          LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) ⊆
        D.scaleElt (nC D) i p c • LocalTheory.leastHull (.finite p)
          (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) :=
  Ind2Tiers.exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero (gap_ne_zero D)

/-- **`κ_max = Δ(D) − s·|log q|`**: the largest LGP-law shift exceeds the `ThetaShift` value
`−s·|log q|` by exactly the gap. -/
theorem shiftMax_eq_gap_sub :
    Wall.shiftMax D = gap D - sFactor (nC D) * D.qPilot.absLogQ := by
  rw [gap_eq_rhs_add]
  unfold Wall.shiftMax
  ring

/-- **The interpolation interval `[−s·|log q|, κ_max]` of `Wall.shiftAlg` is nondegenerate.** -/
theorem neg_s_mul_a_lt_shiftMax : -(sFactor (nC D) * D.qPilot.absLogQ) < Wall.shiftMax D := by
  rw [shiftMax_eq_gap_sub]
  linarith [gap_pos (D := D)]

/-- **The algorithm realizing the variant is never `ThetaShift`.** -/
theorem not_thetaShift_shiftAlg_shiftMax :
    ¬ (Wall.shiftAlg D (Wall.shiftMax D) (Wall.shiftMax_add_V D).le).ThetaShift := by
  rw [Wall.shiftAlg_thetaShift_iff]
  exact (neg_s_mul_a_lt_shiftMax D).ne'

/-- **A non-`ThetaShift` LGP-law algorithm with the wall exists iff the variant holds.** This is
`exists_lgpLaw_wall_iff_variant` with `¬ ThetaShift` added, and `exists_wall_not_thetaShift`
without its hypothesis `¬ SSIneq D`. -/
theorem exists_lgpLaw_wall_not_thetaShift_iff_variant :
    (∃ A : EtaAlg D, A.LGPLaw ∧ A.SHESides ∧ A.Multiradial ∧ A.IPL ∧ Wall D A ∧
      ¬ A.ThetaShift) ↔ Corollary312Variant (concreteVariantData D) := by
  constructor
  · rintro ⟨A, -, -, -, -, hW, -⟩
    exact variant_of_wall A hW
  · intro hV
    have hκ := (Wall.shiftMax_add_V D).le
    refine ⟨Wall.shiftAlg D (Wall.shiftMax D) hκ, Wall.shiftAlg_lgpLaw _ hκ,
      Wall.shiftAlg_sheSides _ hκ, Wall.shiftAlg_multiradial _ hκ, EtaAlg.ipl _, ?_,
      not_thetaShift_shiftAlg_shiftMax D⟩
    rw [Wall.wall_shiftAlg_iff, Wall.shiftMax_add_V]
    exact hV

/-- **Every `shiftAlg` is a set-theoretic transport**: its output depends only on the region
`S.1`. -/
theorem shiftAlg_setTransport (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    (Wall.shiftAlg D κ hκ).SetTransport := by
  classical
  refine ⟨fun R => if h : ∃ U : Region D, IsAdelic D U ∧ InHullOfImage D U ∧
      logVol D U = κ + logVol D R then h.choose else R, fun _ S => ?_⟩
  change (Wall.exists_out_of_shift D κ hκ S).choose = _
  dsimp only
  rw [dif_pos (Wall.exists_out_of_shift D κ hκ S)]

/-- **`shiftAlg` violates (C9) APT.** -/
theorem not_apt_shiftAlg (κ : ℝ)
    (hκ : κ + logVol D (hullOf D (vcI D)) ≤ (concreteVariantData D).rhsData.rhs) :
    ¬ (Wall.shiftAlg D κ hκ).APT := fun h => h (shiftAlg_setTransport D κ hκ)

/-- `Δ(D) + log-vol(hull(VC(I))) = −|log Θ| + s·|log q|` (`gap_eq_rhs_add`). -/
theorem gap_add_logVol_hull_vcI :
    gap D + logVol D (hullOf D (vcI D)) =
      (concreteVariantData D).rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ := by
  rw [gap_eq_rhs_add]
  ring

/-- **The container bounds the window between the walls**: `Δ(D) < −|log Θ| + s·|log q|`,
because `log-vol(hull(VC(I))) > 0`. -/
theorem gap_lt_rhs_add :
    gap D < (concreteVariantData D).rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ := by
  rw [← gap_add_logVol_hull_vcI]
  linarith [ContainerAndWall.logVol_hull_vcI_pos D]

/-- **Summary for every genuine initial Θ-datum**: the gap is positive, the field gap vanishes,
the container volume is positive, and the two add up to `−|log Θ| + s·|log q|`. -/
theorem summary :
    0 < gap D ∧ Ind2Tiers.gapField D = 0 ∧ 0 < logVol D (hullOf D (vcI D)) ∧
      gap D + logVol D (hullOf D (vcI D)) =
        (concreteVariantData D).rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ :=
  ⟨gap_pos, Ind2Tiers.gapField_eq_zero D, ContainerAndWall.logVol_hull_vcI_pos D,
    gap_add_logVol_hull_vcI D⟩

end Synthesis

end WallEquiv

end Iut
