/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.Gap
import Iut.WallEquiv.NonDerivable

/-!
# Three probes that are not on the multiradial roadmap

Nothing here proves `Wall`, `SSIneq` or `Cor312VariantHolds`. The three results separate proof
routes that the existing equivalence tables leave open.

1. **Central scalars kill (Ind2).** If the scaling element is `algebraMap t` for some
   `t ∈ ℚ_p` (`ScalarScale`), it is central in the packet, every `ℚ_p`-linear indeterminacy
   automorphism commutes with it, and `ind2Term` vanishes. The good-reduction case
   `scaleElt = 1` is `scalarScale_of_not_bad`. A bad prime whose `scaleElt` is still a
   rational scalar is not covered by `ind2Term_eq_zero`. For genuine data the scaling element
   is never a rational scalar at a bad place of the distinguished label
   (`Synthesis.not_scalarScale_of_isBadK`), so this route does not close the gap
   (`Synthesis.not_forall_scalarScale_of_bad`).
2. **The gap is exactly the (Ind2)-terms.** `gap D = 0` if and only if every `ind2Term`
   vanishes (`gap_eq_zero_iff_ind2Term`). The literal label-union only enlarges the local term
   (`ind2Term_le_ind2TermLit`), so passing from IUT IV's reading to the literal Corollary 3.12
   cannot remove the obstruction between (Var) and (SS).
3. **A one-sided Θ-link with Kummer drift is not the wall.** On `Thm311Package`, drift
   `k = s − 1` makes the directed inequality exactly `0 ≤ V` (`rowWall_drift_iff_nonneg`).
   Both directions force the Scholze–Stix inequality (`rowWall_symm_imp_ss`); one direction
   does not force the variant (`exists_package_rowWall_not_var`). This is the numerical
   content of `chainModel` (`wallOn_chain_iff`) inside the abstraction that already contains
   every relation between `V`, `a` and `R` proved for genuine initial Θ-data. It is not a
   counterexample to `Corollary312Variant` for a genuine `D`.
-/

namespace Iut

open NumberField
open scoped Pointwise

namespace WallEquiv

open Wall LocalTheory

noncomputable section

variable (D : InitialThetaData.{0})

/-! ### (Ind2) vanishes for central scalar theta values -/

/-- **The scaling element is a rational scalar.** `D.scaleElt = algebraMap t` for some
`t ∈ ℚ_p`. Such an element is central, so it commutes with every `ℚ_p`-linear map. The local
input for this shape is `LocalConstruct.incl_padicEmb` (the inclusion of `padicEmb t` in one
factor is `algebraMap t`); transporting that equality onto `scaleElt`, whose place argument is
`sectPlace` rather than `finPart`, is not part of this file (it is
`Ind2Tiers.scalarScale_of_qroot`). The case `t = 1` is `scalarScale_of_not_bad`. -/
def ScalarScale (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) : Prop :=
  ∃ t : ℚ_[p],
    D.scaleElt (nC D) i p c =
      algebraMap ℚ_[p]
        (Tensor D.Kt (.finite p) (tuple D.placeSect (.finite p) c)) t

/-- Away from the bad residue characteristics the scaling element is `1`, the image of
`1 ∈ ℚ_p`. -/
theorem scalarScale_of_not_bad (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : (p : ℕ) ∉ D.badChars) : ScalarScale D i p c := by
  refine ⟨1, ?_⟩
  rw [scaleElt_eq_one D i p c hbad, map_one]

/-- A `ℚ_p`-linear indeterminacy automorphism commutes with multiplication by a scalar of
`ℚ_p`, and preserves the tensor product of the log-shells, so it preserves the scaled shell. -/
lemma indAut_image_smul_algebraMap {ι : Type} [Fintype ι] (p : Nat.Primes) (c : ι → Place D.Kt)
    (t : ℚ_[p]) (φ : Tensor D.Kt (.finite p) c → Tensor D.Kt (.finite p) c)
    (hφ : φ ∈ indAut D.Kt (.finite p) c) :
    φ '' (algebraMap ℚ_[p] (Tensor D.Kt (.finite p) c) t • shell D.Kt p c) =
      algebraMap ℚ_[p] (Tensor D.Kt (.finite p) c) t • shell D.Kt p c := by
  obtain ⟨e, rfl, he⟩ := LocalConstruct.tensorAut_subset_latticeAut p c hφ
  have himage : (e : Tensor D.Kt (.finite p) c → Tensor D.Kt (.finite p) c) '' shell D.Kt p c =
      shell D.Kt p c := by
    simpa [shell] using he
  ext x
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨e y, ?_, ?_⟩
    · rw [← himage]
      exact ⟨y, hy, rfl⟩
    · change (algebraMap ℚ_[p] _ t) * e y = e ((algebraMap ℚ_[p] _ t) * y)
      rw [← Algebra.smul_def]
      conv_rhs => rw [← Algebra.smul_def]
      exact (map_smul e t y).symm
  · rintro ⟨y, hy, rfl⟩
    rw [← himage] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    refine ⟨(algebraMap ℚ_[p] _ t) * y', ⟨y', hy', rfl⟩, ?_⟩
    change e ((algebraMap ℚ_[p] _ t) * y') = (algebraMap ℚ_[p] _ t) * e y'
    rw [← Algebra.smul_def]
    conv_rhs => rw [← Algebra.smul_def]
    exact map_smul e t y'

/-- If the scaling element is a rational scalar, the (Ind2)-union does not enlarge
`q^{j²}·⊗𝓘`: every indeterminacy image equals that scaled shell. -/
theorem thetaFinite_eq_smul_shell_of_scalarScale (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (h : ScalarScale D i p c) :
    D.thetaFinite (nC D) i p c =
      D.scaleElt (nC D) i p c •
        shell D.Kt p (tuple D.placeSect (.finite p) c) := by
  obtain ⟨t, ht⟩ := h
  rw [D.thetaFinite_eq, ht]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun φ hφ => ?_) ?_
  · exact (indAut_image_smul_algebraMap D p _ t φ hφ).le
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨id, id_mem_indAut D.Kt _ _,
      (indAut_image_smul_algebraMap D p _ t id (id_mem_indAut D.Kt _ _)).symm.le hx⟩

/-- **(Ind2) vanishes on central scalars.** `ind2Term D i p c = 0` whenever the scaling
element is `algebraMap t`. In particular this holds at every prime that is not a bad residue
characteristic (`scalarScale_of_not_bad`), where `scaleElt = 1`. At a bad prime the same
vanishing applies as soon as `scaleElt` is a rational scalar, which `ind2Term_eq_zero` does
not cover. -/
theorem ind2Term_eq_zero_of_scalarScale (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (h : ScalarScale D i p c) : ind2Term D i p c = 0 := by
  obtain ⟨t, ht⟩ := h
  have hs : IsUnit (D.scaleElt (nC D) i p c) := D.isUnit_scaleElt _ i p c
  have hsh := shell_admissible p (tuple D.placeSect (.finite p) c)
  unfold ind2Term
  have hcomp : D.thetaComponent (nC D) i (.finite p) c = D.thetaFinite (nC D) i p c := by
    simp [InitialThetaData.thetaComponent, InitialThetaData.thetaFinite,
      InitialThetaData.thetaComponentOn]
  rw [hcomp, thetaFinite_eq_smul_shell_of_scalarScale D i p c ⟨t, ht⟩, leastHull_units_smul hs hsh,
    sub_self]

/-- **Central scalars at the bad primes close the gap**, and (SS) becomes (Var). For genuine data
the hypothesis never holds (`Synthesis.not_forall_scalarScale_of_bad`). -/
theorem ss_iff_variant_of_scalarScale
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
        (p : ℕ) ∈ D.badChars → ScalarScale D i p c) :
    SSIneq D ↔ Corollary312Variant (concreteVariantData D) :=
  ss_iff_variant_of_ind2Term D fun i p c hp =>
    ind2Term_eq_zero_of_scalarScale D i p c (h i p c hp)

/-! ### The gap is exactly the family of (Ind2)-terms -/

lemma tupleWeight_pos {ι : Type} [Fintype ι] (vQ : RationalPlace)
    (c : ι → LocalTheory.Fiber D.Fmod vQ) : 0 < tupleWeight vQ c :=
  Finset.prod_pos fun _ _ => weight_pos _ _ _

/-- **`Δ(D) = 0` if and only if every (Ind2)-term vanishes.** The forward implication is the
converse of `gap_eq_zero_of_ind2Term`: the tuple weights are positive and every local term is
nonnegative, so a vanishing average forces each term to vanish, including at the bad primes. -/
theorem gap_eq_zero_iff_ind2Term :
    gap D = 0 ↔ ∀ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
        ind2Term D i p c = 0 := by
  constructor
  · intro h i p c
    have hsum : ∑ j : Fin (nC D), ∑ᶠ vQ, gapHullAt D j vQ = 0 := by
      have hdiv := (gap_eq D).symm
      rw [h] at hdiv
      have hn : (nC D : ℝ) ≠ 0 := by exact_mod_cast (nC_pos D).ne'
      exact (div_eq_zero_iff.mp hdiv).resolve_right hn
    have hnn : ∀ j : Fin (nC D), 0 ≤ ∑ᶠ vQ, gapHullAt D j vQ :=
      fun j => finsum_nonneg fun vQ => gapHullAt_nonneg D j vQ
    have hi : ∑ᶠ vQ, gapHullAt D i vQ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hsum i (Finset.mem_univ i)
    classical
    let s := (finite_support_gapHullAt D i).toFinset
    have hsub : Function.support (gapHullAt D i) ⊆ (s : Set RationalPlace) := by
      intro v hv
      exact Finset.mem_coe.mpr ((finite_support_gapHullAt D i).mem_toFinset.mpr hv)
    have hfin : ∑ v ∈ s, gapHullAt D i v = 0 := by
      rw [← finsum_eq_sum_of_support_subset _ hsub]
      exact hi
    have hpt : ∀ v ∈ s, gapHullAt D i v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => gapHullAt_nonneg D i v).mp hfin
    have hgap : gapHullAt D i (.finite p) = 0 := by
      by_cases hv : RationalPlace.finite p ∈ s
      · exact hpt _ hv
      · by_contra hne
        exact hv (Finset.mem_coe.mp (hsub (Function.mem_support.mpr hne)))
    have hsumc : ∑ c' : InitialThetaData.Lab (nC D) i →
        LocalTheory.Fiber D.Fmod (.finite p),
        tupleWeight (.finite p) c' * ind2Term D i p c' = 0 := by
      simpa [gapHullAt] using hgap
    have hterm : tupleWeight (.finite p) c * ind2Term D i p c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
        mul_nonneg (tupleWeight_pos D _ c').le (ind2Term_nonneg D i p c')).mp hsumc c
          (Finset.mem_univ c)
    exact (mul_eq_zero.mp hterm).resolve_left (tupleWeight_pos D _ c).ne'
  · intro h
    exact gap_eq_zero_of_ind2Term D fun i p c _ => h i p c

/-! ### The literal label union does not shrink (Ind2) -/

/-- **The (Ind2)-term of the literal reading** of Corollary 3.12: the same comparison as
`ind2Term`, with the theta-pilot component taken over every label (`litLabels`) instead of the
single label `j` (`ivLabels`). -/
def ind2TermLit (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) : ℝ :=
  componentVol D.Kt (.finite p) (tuple D.placeSect (.finite p) c)
      (leastHull (.finite p) (tuple D.placeSect (.finite p) c)
        (D.thetaFiniteOn (nC D) i (InitialThetaData.litLabels (nC D) i) p c)) -
    componentVol D.Kt (.finite p) (tuple D.placeSect (.finite p) c)
      (D.scaleElt (nC D) i p c •
        leastHull (.finite p) (tuple D.placeSect (.finite p) c)
          (shell D.Kt p (tuple D.placeSect (.finite p) c)))

/-- The distinguished scaled shell sits in the literal theta-pilot component: the identity is an
indeterminacy automorphism and the distinguished label belongs to `litLabels`. -/
lemma smul_shell_subset_thetaLit (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    D.scaleElt (nC D) i p c • shell D.Kt p (tuple D.placeSect (.finite p) c) ⊆
      D.thetaFiniteOn (nC D) i (InitialThetaData.litLabels (nC D) i) p c := by
  intro x hx
  refine Set.mem_iUnion₂.mpr ⟨id, id_mem_indAut D.Kt _ _, ?_⟩
  rw [Set.image_id]
  refine Set.mem_iUnion₂.mpr
    ⟨InitialThetaData.distinguished (nC D) i, by simp [InitialThetaData.litLabels], ?_⟩
  simpa [InitialThetaData.scaleElt] using hx

theorem ind2TermLit_nonneg (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    0 ≤ ind2TermLit D i p c := by
  have hs := D.isUnit_scaleElt _ i p c
  have hsh := shell_admissible p (tuple D.placeSect (.finite p) c)
  have hθ := D.thetaComponentOn_admissible (nC D) i _
    (InitialThetaData.litLabels_nonempty (nC D) i) (.finite p) c
  unfold ind2TermLit
  refine sub_nonneg.mpr (LocalConstruct.componentVol_le_of_subset ?_ ?_ ?_)
  · rw [← leastHull_units_smul hs hsh]
    exact leastHull_mono (smul_shell_subset_thetaLit D i p c) hθ
  · rw [← leastHull_units_smul hs hsh]
    exact LocalConstruct.admissible_haar_pos
      (leastHull_admissible (LocalConstruct.units_smul_mem_admissible hs hsh))
  · exact LocalConstruct.admissible_haar_lt_top (leastHull_admissible hθ)

/-- **The literal reading does not remove (Ind2).** The label-union contains IUT IV's region
(`thetaFiniteOn_mono`), so its hull is at least as large and the local gap term only grows.
A proof that the literal Corollary 3.12 holds does not by itself force `ind2Term = 0`, and a
vanishing literal term does force the IUT IV term to vanish. -/
theorem ind2Term_le_ind2TermLit (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c ≤ ind2TermLit D i p c := by
  unfold ind2Term ind2TermLit
  refine sub_le_sub ?_ le_rfl
  have hsub : D.thetaFinite (nC D) i p c ⊆
      D.thetaFiniteOn (nC D) i (InitialThetaData.litLabels (nC D) i) p c := by
    simpa [InitialThetaData.thetaFinite] using
      D.thetaFiniteOn_mono (nC D) i (InitialThetaData.ivLabels_subset_litLabels (nC D) i) p c
  have hθlit := D.thetaComponentOn_admissible (nC D) i _
    (InitialThetaData.litLabels_nonempty (nC D) i) (.finite p) c
  have hθiv := D.thetaComponentOn_admissible (nC D) i _
    (InitialThetaData.ivLabels_nonempty (nC D) i) (.finite p) c
  have hhull := leastHull_mono hsub hθlit
  exact LocalConstruct.componentVol_le_of_subset hhull
    (LocalConstruct.admissible_haar_pos (leastHull_admissible hθiv))
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible hθlit))

theorem ind2Term_eq_zero_of_ind2TermLit (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (h : ind2TermLit D i p c = 0) : ind2Term D i p c = 0 :=
  le_antisymm (h ▸ ind2Term_le_ind2TermLit D i p c) (ind2Term_nonneg D i p c)

/-! ### One-sided drift is not the variant -/

namespace NonDerivable

/-- **The variant inequality on a package**: `−a ≤ R`, i.e. `−|log q| ≤ −|log Θ|`. -/
def Thm311Package.Var (P : Thm311Package) : Prop := -P.a ≤ P.R

/-- **The directed wall with Kummer drift `k`**: `(s − 1 − k)·a ≤ V`. This is the numerical
content of `(chainModel D k).WallOn thetaRow` (`wallOn_chain_iff`). -/
def Thm311Package.RowWall (P : Thm311Package) (k : ℝ) : Prop :=
  (P.s - 1 - k) * P.a ≤ P.V

/-- **Drift `k = s − 1` is exactly nonnegativity of the container.** The directed wall at this
drift says `0 ≤ V` and nothing about `a` or `R`. -/
theorem rowWall_drift_iff_nonneg (P : Thm311Package) :
    P.RowWall (P.s - 1) ↔ 0 ≤ P.V := by
  unfold Thm311Package.RowWall
  have : (P.s - 1 - (P.s - 1)) * P.a = 0 := by ring
  rw [this]

/-- **Both directions of a drift cancel.** If the directed wall holds for `k` and for `−k`,
the drifts drop out and the Scholze–Stix inequality remains. This is `ss_of_wallOn_pair`
with the Hodge theaters forgotten. -/
theorem rowWall_symm_imp_ss (P : Thm311Package) {k : ℝ}
    (hk : P.RowWall k) (hk' : P.RowWall (-k)) : P.SS := by
  unfold Thm311Package.RowWall Thm311Package.SS at *
  linarith

/-- **One direction does not yield the variant.** For `ℓ = 7` (`s = 14/3`, `a = 1`) the package
with `V = 0` and `R = −s·a` satisfies the coupling `V − s·a ≤ R` proved for genuine data, the
directed wall at drift `s − 1` (equivalently `0 ≤ V`), and neither the Scholze–Stix inequality
nor `−a ≤ R`. So a proof of the one-sided wall of `chainModel` at this drift, or of `0 ≤ V`
alone, cannot be a proof of the variant inside `Thm311Package`. -/
theorem exists_package_rowWall_not_var :
    ∃ (P : Thm311Package) (k : ℝ), P.RowWall k ∧ ¬ P.Var ∧ ¬ P.SS ∧ 0 ≤ P.V := by
  have hs : sFactor ((7 - 1) / 2) = 14 / 3 := by rw [sFactor_eq (by norm_num)]; norm_num
  have hVR : (0 : ℝ) - sFactor ((7 - 1) / 2) * (14 / (2 * (7 : ℕ))) ≤ -(14 / 3) := by
    rw [hs]; norm_num
  let P := family 7 (by norm_num) (by norm_num) 14 (by norm_num) 0 (-(14 / 3)) hVR
  refine ⟨P, P.s - 1, (rowWall_drift_iff_nonneg P).mpr ?_, ?_, ?_, ?_⟩
  · simp [P, family]
  · intro h
    have ha : P.a = 1 := by simp [P, family]; norm_num
    have hR : P.R = -(14 / 3) := by simp [P, family]
    rw [Thm311Package.Var, ha, hR] at h
    norm_num at h
  · intro h
    have ha : P.a = 1 := by simp [P, family]; norm_num
    have hsP : P.s = 14 / 3 := by
      simp only [P, Thm311Package.s, Thm311Package.ellStar, family]
      exact hs
    have hV : P.V = 0 := by simp [P, family]
    rw [Thm311Package.SS, ha, hsP, hV] at h
    norm_num at h
  · simp [P, family]

end NonDerivable

end

end WallEquiv

end Iut
