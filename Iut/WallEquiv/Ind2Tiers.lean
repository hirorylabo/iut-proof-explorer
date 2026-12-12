/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.Unexplored

/-!
# The small (Ind2)-tiers and a generalization of `ScalarScale`

Nothing here proves `Wall`, `SSIneq` or `Cor312VariantHolds`. The file locates exactly where
the gap `Δ(D)` between (Var) and (SS) (`Iut/WallEquiv/Gap.lean`) can come from, and enlarges the
class of scaling elements for which `ind2Term` vanishes (`Iut/WallEquiv/Unexplored.lean`).

## 1. The tiers of the (Ind2)-indeterminacy on `Tensor K (.finite p) c`

* `unitScalarAut p c`: multiplication by `(u : ℚ_p)`, `u ∈ ℤ_p^×` (the scalar action of `Ism`);
* `fieldAut p c := galAut (.finite p) c`: the tensor products `⊗_j σ_j` of `ℚ_p`-algebra
  automorphisms `σ_j` of the factors (the class `galAut` of `Indeterminacy.lean` is reused);
* `fieldUnitAut p c`: a `ℤ_p^×`-scalar composed with an element of `fieldAut`.

The chain requested as `unitScalarAut ⊆ fieldAut ⊆ tensorAut ⊆ latticeAut` is **false** at its
first step: a ring endomorphism fixes `1`, while `u·1 = u`. Precisely
(`not_unitScalarAut_subset_fieldAut`, `eq_id_of_mem_unitScalarAut_of_mem_fieldAut`), for a
nontrivial packet `unitScalarAut ∩ fieldAut = {id}` and `−1 ∈ unitScalarAut ∖ fieldAut`. The
correct statement is a diamond (`tier_chain`, `unitScalarAut_subset_latticeAut`,
`fieldAut_subset_tensorAut`, `fieldAut_subset_latticeAut`):

`unitScalarAut ∪ fieldAut ⊆ fieldUnitAut ⊆ tensorAut ⊆ latticeAut`.

The inclusion `unitScalarAut ⊆ tensorAut` needs that the log-shell `𝓘_v` of a factor is stable
under `ℤ_p`-scalars (`smul_padicInt_mem_factorLogShell`: approximate `a ∈ ℤ_p` by `n ∈ ℕ`,
`n·𝓘_v ⊆ 𝓘_v` by the homomorphism property of `log`, `(a − n)·𝓘_v ⊆ {‖y‖ ≤ 1} ⊆ 𝓘_v`), and
that the index type of the packet is nonempty.

## 2. Field automorphisms preserve the norm; the (Ind2)-term for the small tiers vanishes

* `norm_algEquiv_completion_eq`: every `ℚ_p`-algebra automorphism `τ` of a completion `K_w`
  (`w ∣ p`) satisfies `‖τ x‖ = ‖x‖`, for every `p` (tame or wild, `p = 2` or odd) and every
  ramification. The proof is elementary: `τ` is bicontinuous (`ℚ_p`-linear, finite-dimensional),
  so it preserves the open and the closed unit ball, hence the order of the norms
  (`norm_le_iff_of_ringEquiv`); the group `Aut_{ℚ_p}(K_w)` is finite, so `τ^n = 1`, and
  `‖x‖ < ‖τ x‖` would force a strictly increasing chain `‖τ^k x‖` (`norm_apply_le_of_iterate`).
  Factorwise form: `exists_norm_eq_algEquiv_factor`.
* `FieldStable s`: `⊗_j σ_j (s) = s·r` with `r ∈ (R_I)^∼` for every `σ`; every inclusion of a
  nonzero element of a factor over `p` is field-stable (`fieldStable_incl`), in particular
  `D.scaleElt` (`fieldStable_scaleElt`).
* `thetaWith p c G s := ⋃_{φ ∈ G} φ(s·⊗𝓘)` and, for the initial Θ-data `D`,
  `ind2TermWith D i p c G`, the (Ind2)-term with the indeterminacy `G`. For `G = tensorAut` it is
  `ind2Term` (`ind2Term_eq_ind2TermWith`).
  - `ind2TermWith_nonneg`, `ind2TermWith_mono`: monotone in `G` among subsets of `latticeAut`
    containing the identity; `ind2TermWith_fieldUnitAut_le_ind2Term`,
    `ind2Term_le_ind2TermWith_latticeAut`.
  - `ind2TermWith_unitScalarAut_eq_zero` (for every unit `s`), `ind2TermWith_fieldAut_eq_zero`,
    `ind2TermWith_fieldUnitAut_eq_zero`: **identically zero at every finite prime**.
  - `gapWith D F` is the local formula `gap_eq` with the family `F` in place of `tensorAut`;
    `gapWith_tensorAutFamily : gapWith D tensorAutFamily = gap D`; `gapField_eq_zero`,
    `gapUnitScalar_eq_zero`, `gapFieldUnit_eq_zero`. This is a statement about the local
    formula for the gap; it does not rebuild the formal (Var)/(SS) walls for the smaller
    indeterminacy.
  - Exact criterion: `ind2TermWith_eq_zero_iff`, `ind2Term_eq_zero_iff`,
    `gap_eq_zero_iff_images`: `Δ(D) = 0` iff no `φ ∈ tensorAut` moves `q^{j²}·⊗𝓘` outside
    `q^{j²}·hull(⊗𝓘)`; and `exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero`: if `Δ(D) ≠ 0`
    the escaping `φ` lies in `tensorAut ∖ fieldUnitAut`. The gap arises purely from the
    enlargement of `fieldUnitAut` to `tensorAut`.

## 3. Generalizing `ScalarScale`

`ScalarScale` asks for `D.scaleElt = algebraMap t`. The mechanism of its proof is only that
`φ(t·⊗𝓘) = t·⊗𝓘` for every lattice automorphism `φ` (`image_smul_tensorLogShell`). Hence:

* `thetaWith_eq_smul_shell`, `leastHull_thetaWith_eq_of_smul_shell_eq`: it suffices that
  `s·⊗𝓘 = t·⊗𝓘` for some `t ∈ ℚ_p`; `leastHull_thetaWith_eq_of_sandwich` weakens this to
  `s·⊗𝓘 ⊆ t·⊗𝓘 ⊆ s·hull(⊗𝓘)`.
* `smul_tensorLogShell_eq_of_subset`: for a unit `u` of the maximal order `(R_I)^∼` (`u` and
  `u⁻¹` integral), `u·⊗𝓘 ⊆ ⊗𝓘` already gives `u·⊗𝓘 = ⊗𝓘` (Haar measure: the modulus of `u` is
  `1`, and `u·⊗𝓘` is closed in the open `⊗𝓘`).
* `ind2Term_eq_zero_of_scaleElt_eq_mul`: `D.scaleElt = algebraMap t * u` with `u`, `u⁻¹`
  integral and `u·⊗𝓘 ⊆ ⊗𝓘` gives `ind2Term = 0`, without `D.scaleElt ∈ range algebraMap`
  (`ind2Term_eq_zero_of_scalarScale'` is the case `u = 1`).
* `ind2Term_eq_zero_of_odd_unramified`: takes `Odd p` and all places over `p` unramified, and
  gives `ind2Term = 0` without referencing `p ∉ D.badChars` in the proof (note: for genuine
  `InitialThetaData`, `ell_dvd_ramIdx_of_bad` implies `hunr` forces `p ∉ D.badChars`; the
  single-place version in `Ind2Orbit` handles good places over mixed-profile bad primes).
* `scalarScale_of_qroot`: the bridge from `sectPlace` to `finPart` left open in
  `Unexplored.lean`, through `incl_padicEmb'` (the inclusion of `padicEmb t` is `algebraMap t`
  at an arbitrary place `w ∣ p`, proved by `obtain rfl : w = finPart K (c j)`).
-/

namespace Iut

namespace WallEquiv

namespace Ind2Tiers

open NumberField MeasureTheory LocalConstruct
open scoped TensorProduct Pointwise

universe u

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]

/-! ### The log-shell of a factor is stable under `ℤ_p`-scalars -/

section FactorScalar

variable (p : Nat.Primes)

lemma logShell_add_mem {w : FinitePlace K} (hpk : ‖((p : ℕ) : completionAt K w)‖ < 1)
    {y₁ y₂ : completionAt K w} (h₁ : y₁ ∈ Iut.logShell (completionAt K w) p)
    (h₂ : y₂ ∈ Iut.logShell (completionAt K w) p) :
    y₁ + y₂ ∈ Iut.logShell (completionAt K w) p := by
  obtain ⟨u₁, hu₁, rfl⟩ := h₁
  obtain ⟨u₂, hu₂, rfl⟩ := h₂
  refine ⟨u₁ * u₂, PadicLogVolume.norm_mul_sub_one_lt hu₁ hu₂, ?_⟩
  rw [PadicLogVolume.padicLog_mul p.2 hpk hu₁ hu₂, mul_add]

lemma natCast_mul_mem_logShell {w : FinitePlace K} (hpk : ‖((p : ℕ) : completionAt K w)‖ < 1)
    (n : ℕ) {y : completionAt K w} (hy : y ∈ Iut.logShell (completionAt K w) p) :
    (n : completionAt K w) * y ∈ Iut.logShell (completionAt K w) p := by
  obtain ⟨u, hu, rfl⟩ := hy
  refine ⟨u ^ n, PadicLogVolume.norm_pow_sub_one_lt hu n, ?_⟩
  rw [PadicLogVolume.padicLog_pow p.2 hpk hu n]
  ring

/-- **The log-shell of a completion is stable under `ℤ_p`-scalars**: for `a ∈ ℤ_p`, `a·y ∈ 𝓘_w`
for `y ∈ 𝓘_w`. Approximate `a` by a natural number `n`; `n·y ∈ 𝓘_w` (homomorphism property of the
logarithm), and `(a − n)·y` lies in the unit ball, which is contained in `𝓘_w`. -/
lemma padicEmb_mul_mem_logShell {w : FinitePlace K} (hw : residueChar w = (p : ℕ)) (a : ℤ_[p])
    {y : completionAt K w} (hy : y ∈ Iut.logShell (completionAt K w) p) :
    padicEmb hw ((a : ℤ_[p]) : ℚ_[p]) * y ∈ Iut.logShell (completionAt K w) p := by
  have hpk : ‖((p : ℕ) : completionAt K w)‖ < 1 := norm_natCast_lt_one_completion hw
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Iut.logShell_isBounded p.2 hpk)
  have hM' : ∀ z ∈ Iut.logShell (completionAt K w) p, ‖z‖ ≤ max M 0 :=
    fun z hz => (hM z hz).trans (le_max_left _ _)
  have hMpos : 0 < max M 0 + 1 := by positivity
  have hcont := (continuous_padicEmb hw).continuousAt (x := (0 : ℚ_[p]))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ'⟩ := hcont (1 / (max M 0 + 1)) (by positivity)
  obtain ⟨n, hn⟩ := (PadicInt.denseRange_natCast (p := (p : ℕ))).exists_dist_lt a hδ
  have hsub : ‖(a : ℚ_[p]) - (n : ℚ_[p])‖ < δ := by
    have : ‖a - (n : ℤ_[p])‖ < δ := by rwa [dist_eq_norm] at hn
    rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at this
  have h1 := hδ' (x := (a : ℚ_[p]) - (n : ℚ_[p])) (by rwa [dist_zero_right])
  simp only [map_zero, dist_zero_right, map_sub, map_natCast] at h1
  have hyM := hM' y hy
  have hball : (padicEmb hw (a : ℚ_[p]) - (n : completionAt K w)) * y ∈
      Iut.logShell (completionAt K w) p := by
    refine closedBall_subset_logShell p.2 hpk ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    calc ‖padicEmb hw (a : ℚ_[p]) - (n : completionAt K w)‖ * ‖y‖
        ≤ 1 / (max M 0 + 1) * max M 0 :=
          mul_le_mul h1.le hyM (norm_nonneg _) (by positivity)
      _ ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hMpos]
        linarith
  have := logShell_add_mem p hpk (natCast_mul_mem_logShell p hpk n hy) hball
  convert this using 1
  ring

/-- **The log-shell of a factor is stable under `ℤ_p`-scalars.** -/
lemma smul_padicInt_mem_factorLogShell (v : Place K) (a : ℤ_[p]) {b : Factor K p v}
    (hb : b ∈ factorLogShell p v) : ((a : ℤ_[p]) : ℚ_[p]) • b ∈ factorLogShell p v := by
  by_cases h : IsOver K p v
  · obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨padicEmb h.residueChar_finPart ((a : ℤ_[p]) : ℚ_[p]) * y,
      padicEmb_mul_mem_logShell p h.residueChar_finPart a hy, ?_⟩
    rw [Algebra.smul_def, algebraMap_factor_apply_of_isOver p v h, map_mul]
  · haveI := subsingleton_factor p v h
    exact ⟨0, zero_mem_logShell, Subsingleton.elim _ _⟩

end FactorScalar

/-! ### Field automorphisms of a local factor do not increase the norm -/

section NormLemmas

variable {L : Type*} [NormedField L]

/-- A continuous ring automorphism of a normed field preserves the open unit ball. -/
lemma norm_lt_one_of_ringEquiv (τ : L ≃+* L) (hτ : Continuous τ) {x : L} (hx : ‖x‖ < 1) :
    ‖τ x‖ < 1 := by
  rw [Iut.norm_lt_one_iff_tendsto_pow] at hx ⊢
  have h := (hτ.tendsto 0).comp hx
  rw [map_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, map_pow]

/-- A bicontinuous ring automorphism of a normed field preserves the closed unit ball: if
`‖τ x‖ > 1` then `‖(τ x)⁻¹‖ < 1`, so `‖x⁻¹‖ = ‖τ⁻¹ (τ x)⁻¹‖ < 1`. -/
lemma norm_le_one_of_ringEquiv (τ : L ≃+* L) (hτ' : Continuous τ.symm) {x : L}
    (hx : ‖x‖ ≤ 1) : ‖τ x‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : ‖(τ x)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ h
  have h2 := norm_lt_one_of_ringEquiv τ.symm hτ' h1
  rw [map_inv₀, RingEquiv.symm_apply_apply, norm_inv] at h2
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at h
    linarith
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have : 1 < ‖x‖ := by
    rw [inv_lt_one_iff₀] at h2
    exact h2.resolve_left (not_le.mpr hpos)
  linarith

/-- A bicontinuous ring automorphism of a normed field preserves the order of the norms. -/
lemma norm_le_iff_of_ringEquiv (τ : L ≃+* L) (hτ : Continuous τ) (hτ' : Continuous τ.symm)
    {x y : L} (hy : y ≠ 0) : ‖τ x‖ ≤ ‖τ y‖ ↔ ‖x‖ ≤ ‖y‖ := by
  have hτy : τ y ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hy
  constructor
  · intro h
    have h1 : ‖τ x / τ y‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hτy)]
      exact h
    have h2 := norm_le_one_of_ringEquiv τ.symm (by simpa using hτ) h1
    rw [map_div₀, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, norm_div,
      div_le_one (norm_pos_iff.mpr hy)] at h2
    exact h2
  · intro h
    have h1 : ‖x / y‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hy)]
      exact h
    have h2 := norm_le_one_of_ringEquiv τ hτ' h1
    rw [map_div₀, norm_div, div_le_one (norm_pos_iff.mpr hτy)] at h2
    exact h2

lemma norm_lt_of_ringEquiv (τ : L ≃+* L) (hτ : Continuous τ) (hτ' : Continuous τ.symm)
    {x y : L} (h : ‖y‖ < ‖x‖) : ‖τ y‖ < ‖τ x‖ := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, norm_zero]
    have hx : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      exact absurd h (lt_irrefl _)
    exact norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hx)
  · by_contra hcon
    exact absurd ((norm_le_iff_of_ringEquiv τ hτ hτ' hy).mp (not_lt.mp hcon)) (not_le.mpr h)

/-- **A bicontinuous ring automorphism of finite order does not increase the norm**: if
`‖x‖ < ‖τ x‖`, then `‖τ^k x‖` is strictly increasing in `k`, contradicting `τ^n x = x`. -/
lemma norm_apply_le_of_iterate (τ : L ≃+* L) (hτ : Continuous τ) (hτ' : Continuous τ.symm)
    {n : ℕ} (hn : 0 < n) (hτn : ∀ x, τ^[n] x = x) (x : L) : ‖τ x‖ ≤ ‖x‖ := by
  by_contra hlt
  push Not at hlt
  have hmono : StrictMono fun k : ℕ => ‖τ^[k] x‖ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    induction k with
    | zero => simpa using hlt
    | succ k ih =>
      have := norm_lt_of_ringEquiv τ hτ hτ' ih
      rw [Function.iterate_succ_apply' τ (k + 1) x, Function.iterate_succ_apply' τ k x]
      simpa [Function.iterate_succ_apply'] using this
  have := hmono hn
  simp only [Function.iterate_zero, id_eq, hτn x] at this
  exact lt_irrefl _ this

end NormLemmas

/-! ### The tiers of the (Ind2)-indeterminacy -/

section Tiers

variable (p : Nat.Primes) (c : ι → Place K)

/-- **The `ℤ_p^×`-scalar tier** `unitScalarAut p c`: multiplication of the packet by
`(u : ℚ_p)`, `u ∈ ℤ_p^×` (the scalar action of `Ism`, IUT III, Proposition 1.2(vi)). -/
def unitScalarAut : Set (Tensor K (.finite p) c → Tensor K (.finite p) c) :=
  {φ | ∃ u : ℤ_[p]ˣ, ∀ x, φ x = ((u : ℤ_[p]) : ℚ_[p]) • x}

/-- **The field-automorphism tier** `fieldAut p c`: the tensor products `⊗_j σ_j` of
`ℚ_p`-algebra automorphisms `σ_j` of the factors. This is the class `galAut (.finite p) c` of
`Indeterminacy.lean`, reused verbatim. -/
def fieldAut : Set (Tensor K (.finite p) c → Tensor K (.finite p) c) :=
  galAut (.finite p) c

/-- **The mixed tier** `fieldUnitAut p c`: a `ℤ_p^×`-scalar composed with a tensor product of
factorwise `ℚ_p`-algebra automorphisms. It contains both `unitScalarAut` and `fieldAut`. -/
def fieldUnitAut : Set (Tensor K (.finite p) c → Tensor K (.finite p) c) :=
  {φ | ∃ (u : ℤ_[p]ˣ) (ψ : Tensor K (.finite p) c → Tensor K (.finite p) c),
    ψ ∈ fieldAut p c ∧ ∀ x, φ x = ((u : ℤ_[p]) : ℚ_[p]) • ψ x}

variable {p c}

lemma mem_fieldAut_iff {φ : Tensor K (.finite p) c → Tensor K (.finite p) c} :
    φ ∈ fieldAut p c ↔ ∃ σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j),
      φ = ⇑(mapAlgHom (.finite p) c σ) := Iff.rfl

variable (p c)

lemma id_mem_unitScalarAut : id ∈ unitScalarAut p c :=
  ⟨1, fun x => by simp⟩

lemma id_mem_fieldAut : id ∈ fieldAut p c := id_mem_galAut (.finite p) c

lemma id_mem_fieldUnitAut : id ∈ fieldUnitAut p c :=
  ⟨1, id, id_mem_fieldAut p c, fun x => by simp⟩

variable {p c}

lemma unitScalarAut_subset_fieldUnitAut : unitScalarAut p c ⊆ fieldUnitAut p c := by
  rintro φ ⟨u, hu⟩
  exact ⟨u, id, id_mem_fieldAut p c, fun x => hu x⟩

lemma fieldAut_subset_fieldUnitAut : fieldAut p c ⊆ fieldUnitAut p c := by
  intro φ hφ
  exact ⟨1, φ, hφ, fun x => by simp⟩

/-- The unit `u ∈ ℤ_p^×` as a unit of `ℚ_p`. -/
noncomputable def unitToRat (u : ℤ_[p]ˣ) : ℚ_[p]ˣ :=
  Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom u

lemma coe_unitToRat (u : ℤ_[p]ˣ) : ((unitToRat u : ℚ_[p]ˣ) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) := rfl

lemma smulOfUnit_apply' (u : ℤ_[p]ˣ) {M : Type*} [AddCommGroup M] [Module ℚ_[p] M] (x : M) :
    LinearEquiv.smulOfUnit (unitToRat u) x = ((u : ℤ_[p]) : ℚ_[p]) • x := rfl

/-- A `ℚ_p`-algebra automorphism of a factor preserves the log-shell exactly. -/
lemma algEquiv_image_factorLogShell_eq (v : Place K) (σ : Factor K p v ≃ₐ[ℚ_[p]] Factor K p v) :
    σ '' factorLogShell p v = factorLogShell p v := by
  refine Set.Subset.antisymm (algEquiv_image_factorLogShell_subset p v σ) fun b hb => ?_
  exact ⟨σ.symm b, algEquiv_image_factorLogShell_subset p v σ.symm ⟨b, hb, rfl⟩, by simp⟩

/-- A `ℤ_p^×`-scalar preserves the log-shell of a factor exactly. -/
lemma smul_unit_image_factorLogShell_eq (v : Place K) (u : ℤ_[p]ˣ) :
    (fun b : Factor K p v => ((u : ℤ_[p]) : ℚ_[p]) • b) '' factorLogShell p v =
      factorLogShell p v := by
  refine Set.Subset.antisymm ?_ fun b hb => ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact smul_padicInt_mem_factorLogShell p v _ hb
  · refine ⟨(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • b,
      smul_padicInt_mem_factorLogShell p v _ hb, ?_⟩
    simp only [smul_smul]
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one, one_smul]

lemma trans_smul_image_factorLogShell_eq (v : Place K) (σ : Factor K p v ≃ₐ[ℚ_[p]] Factor K p v)
    (u : ℤ_[p]ˣ) :
    (σ.toLinearEquiv.trans (LinearEquiv.smulOfUnit (unitToRat u))) '' factorLogShell p v =
      factorLogShell p v := by
  have : ⇑(σ.toLinearEquiv.trans (LinearEquiv.smulOfUnit (unitToRat u))) =
      (fun b : Factor K p v => ((u : ℤ_[p]) : ℚ_[p]) • b) ∘ σ := rfl
  rw [this, Set.image_comp, algEquiv_image_factorLogShell_eq, smul_unit_image_factorLogShell_eq]

/-- **The mixed tier lies in `tensorAut`** (the packet is indexed by a nonempty family). -/
theorem fieldUnitAut_subset_tensorAut [Nonempty ι] : fieldUnitAut p c ⊆ tensorAut p c := by
  classical
  rintro φ ⟨u, ψ, ⟨σ, rfl⟩, hφ⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let g : ∀ j, Factor K p (c j) ≃ₗ[ℚ_[p]] Factor K p (c j) := fun j =>
    if j = j₀ then (σ j).toLinearEquiv.trans (LinearEquiv.smulOfUnit (unitToRat u))
    else (σ j).toLinearEquiv
  refine ⟨g, fun j => ?_, ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      simp only [g, if_true]
      exact trans_smul_image_factorLogShell_eq _ (σ _) u
    · simp only [g, hj, if_false]
      exact algEquiv_image_factorLogShell_eq _ (σ j)
  · funext x
    rw [hφ x]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [map_smul, PiTensorProduct.congr_tprod, map_smul, mapAlgHom_tprod, smul_comm]
      congr 1
      have : (fun j => g j (m j)) =
          Function.update (fun j => σ j (m j)) j₀ (((u : ℤ_[p]) : ℚ_[p]) • σ j₀ (m j₀)) := by
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp [g]
          rfl
        · simp [g, hj]
      rw [this, MultilinearMap.map_update_smul, Function.update_eq_self]
    | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]

/-- **The field tier lies in `tensorAut`.** -/
theorem fieldAut_subset_tensorAut : fieldAut p c ⊆ tensorAut p c := by
  rintro φ ⟨σ, rfl⟩
  refine ⟨fun j => (σ j).toLinearEquiv, fun j => algEquiv_image_factorLogShell_eq _ (σ j), ?_⟩
  funext x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, PiTensorProduct.congr_tprod, map_smul, mapAlgHom_tprod]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The `ℤ_p^×`-scalar tier lies in `tensorAut`** (the packet is indexed by a nonempty
family): `u·(⊗_j x_j) = ⊗_j y_j` with `y_{j₀} = u·x_{j₀}`. -/
theorem unitScalarAut_subset_tensorAut [Nonempty ι] : unitScalarAut p c ⊆ tensorAut p c :=
  unitScalarAut_subset_fieldUnitAut.trans fieldUnitAut_subset_tensorAut

lemma smul_unit_image_tensorLogShell_eq (u : ℤ_[p]ˣ) :
    (fun y : Tensor K (.finite p) c => ((u : ℤ_[p]) : ℚ_[p]) • y) '' tensorLogShell p c =
      tensorLogShell p c := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    change ((u : ℤ_[p]) : ℚ_[p]) • y ∈ tensorLogShell p c
    rw [← padicInt_smul_def]
    exact Submodule.smul_mem _ _ hy
  · refine ⟨(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • y, ?_, ?_⟩
    · rw [← padicInt_smul_def]
      exact Submodule.smul_mem _ _ hy
    · simp only [smul_smul]
      rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one, one_smul]

/-- Composing a lattice automorphism with a `ℤ_p^×`-scalar gives a lattice automorphism. -/
lemma smul_unit_comp_mem_latticeAut {φ : Tensor K (.finite p) c → Tensor K (.finite p) c}
    (hφ : φ ∈ latticeAut p c) (u : ℤ_[p]ˣ) :
    (fun x => ((u : ℤ_[p]) : ℚ_[p]) • φ x) ∈ latticeAut p c := by
  obtain ⟨e, rfl, he⟩ := hφ
  refine ⟨e.trans (LinearEquiv.smulOfUnit (unitToRat u)), rfl, ?_⟩
  have : ⇑(e.trans (LinearEquiv.smulOfUnit (unitToRat u))) =
      (fun y : Tensor K (.finite p) c => ((u : ℤ_[p]) : ℚ_[p]) • y) ∘ e := rfl
  rw [this, Set.image_comp, he, smul_unit_image_tensorLogShell_eq]

/-- **The `ℤ_p^×`-scalar tier lies in `latticeAut`** (no hypothesis on the index type). -/
theorem unitScalarAut_subset_latticeAut : unitScalarAut p c ⊆ latticeAut p c := by
  rintro φ ⟨u, hu⟩
  have : φ = fun x => ((u : ℤ_[p]) : ℚ_[p]) • id x := funext hu
  rw [this]
  exact smul_unit_comp_mem_latticeAut (id_mem_latticeAut p c) u

/-- **The field tier lies in `latticeAut`.** -/
theorem fieldAut_subset_latticeAut : fieldAut p c ⊆ latticeAut p c :=
  fieldAut_subset_tensorAut.trans (tensorAut_subset_latticeAut p c)

/-- **The mixed tier lies in `latticeAut`** (no hypothesis on the index type). -/
theorem fieldUnitAut_subset_latticeAut : fieldUnitAut p c ⊆ latticeAut p c := by
  rintro φ ⟨u, ψ, hψ, hφ⟩
  have : φ = fun x => ((u : ℤ_[p]) : ℚ_[p]) • ψ x := funext hφ
  rw [this]
  exact smul_unit_comp_mem_latticeAut (fieldAut_subset_latticeAut hψ) u

/-- **The inclusion chain of the (Ind2)-tiers.** The two smallest tiers `unitScalarAut` and
`fieldAut` are *incomparable* (`not_unitScalarAut_subset_fieldAut`,
`not_fieldAut_subset_unitScalarAut`), and both lie in the mixed tier `fieldUnitAut`:
`unitScalarAut ∪ fieldAut ⊆ fieldUnitAut ⊆ tensorAut ⊆ latticeAut`. -/
theorem tier_chain [Nonempty ι] :
    unitScalarAut p c ⊆ fieldUnitAut p c ∧ fieldAut p c ⊆ fieldUnitAut p c ∧
      fieldUnitAut p c ⊆ tensorAut p c ∧ tensorAut p c ⊆ latticeAut p c :=
  ⟨unitScalarAut_subset_fieldUnitAut, fieldAut_subset_fieldUnitAut,
    fieldUnitAut_subset_tensorAut, tensorAut_subset_latticeAut p c⟩

/-- The `ℤ_p^×`-scalars that are also field automorphisms are trivial, as soon as the packet is
nontrivial: a ring endomorphism fixes `1`, while `u·1 = u`. -/
theorem eq_id_of_mem_unitScalarAut_of_mem_fieldAut [Nontrivial (Tensor K (.finite p) c)]
    {φ : Tensor K (.finite p) c → Tensor K (.finite p) c} (h₁ : φ ∈ unitScalarAut p c)
    (h₂ : φ ∈ fieldAut p c) : φ = id := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨σ, rfl⟩ := h₂
  have h1 : ((u : ℤ_[p]) : ℚ_[p]) • (1 : Tensor K (.finite p) c) = 1 := by
    rw [← hu 1]
    exact map_one _
  have h2 : ((u : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [Algebra.smul_def, mul_one, ← map_one (algebraMap ℚ_[p] (Tensor K (.finite p) c))] at h1
    exact (algebraMap ℚ_[p] (Tensor K (.finite p) c)).injective h1
  funext x
  rw [hu x, h2, one_smul]
  rfl

/-- **`unitScalarAut ⊄ fieldAut`**: the scalar `−1 ∈ ℤ_p^×` is not a tensor product of
algebra automorphisms (it does not fix `1`). The chain `unitScalarAut ⊆ fieldAut` is false. -/
theorem not_unitScalarAut_subset_fieldAut [Nontrivial (Tensor K (.finite p) c)] :
    ¬ unitScalarAut p c ⊆ fieldAut p c := by
  intro h
  have hmem : (fun x : Tensor K (.finite p) c => (((-1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • x) ∈
      unitScalarAut p c := ⟨-1, fun x => rfl⟩
  have hid := eq_id_of_mem_unitScalarAut_of_mem_fieldAut hmem (h hmem)
  have h1 := congrFun hid 1
  simp only [id_eq, Units.val_neg, Units.val_one, PadicInt.coe_neg, PadicInt.coe_one,
    neg_smul, one_smul] at h1
  have h2 : (algebraMap ℚ_[p] (Tensor K (.finite p) c)) (-1) =
      algebraMap ℚ_[p] (Tensor K (.finite p) c) 1 := by
    rw [map_neg, map_one]
    exact h1
  have h3 := (algebraMap ℚ_[p] (Tensor K (.finite p) c)).injective h2
  have : (2 : ℚ_[p]) = 0 := by linear_combination -h3
  exact two_ne_zero this

/-- **`fieldAut ⊄ unitScalarAut`**: a nontrivial field automorphism is not a scalar. Here the
witness is a hypothesis: some factorwise automorphism with `⊗_j σ_j ≠ id`. -/
theorem not_fieldAut_subset_unitScalarAut
    (σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j))
    [Nontrivial (Tensor K (.finite p) c)]
    (hσ : ⇑(mapAlgHom (.finite p) c σ) ≠ id) : ¬ fieldAut p c ⊆ unitScalarAut p c := by
  intro h
  exact hσ (eq_id_of_mem_unitScalarAut_of_mem_fieldAut (h ⟨σ, rfl⟩) ⟨σ, rfl⟩)

/-! ### Field automorphisms act on elementary scalings by an integral factor -/

section Valuation

variable (p : Nat.Primes) {c : ι → Place K}

/-- **A `ℚ_p`-algebra automorphism of `K_w` does not increase the norm** (indeed it preserves
it). The automorphism group is finite, so `τ` has finite order, and a bicontinuous ring
automorphism of finite order preserves the order of the norms (`norm_apply_le_of_iterate`). No
hypothesis on `p` (tame or wild, `p = 2` or odd) or on the ramification of `w` is needed. -/
lemma norm_algEquiv_completion_le {w : FinitePlace K} (hw : residueChar w = (p : ℕ)) :
    letI := padicAlgebra hw
    ∀ (τ : completionAt K w ≃ₐ[ℚ_[p]] completionAt K w) (x : completionAt K w), ‖τ x‖ ≤ ‖x‖ := by
  letI := padicAlgebra hw
  haveI := finite_padicAlgebra hw
  haveI : ContinuousSMul ℚ_[p] (completionAt K w) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb hw)
  haveI := AlgEquiv.fintype ℚ_[p] (completionAt K w)
  intro τ x
  have hτ : Continuous τ.toRingEquiv := LinearMap.continuous_of_finiteDimensional τ.toLinearMap
  have hτ' : Continuous τ.toRingEquiv.symm :=
    LinearMap.continuous_of_finiteDimensional τ.symm.toLinearMap
  obtain ⟨n, hn, hτn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
  refine norm_apply_le_of_iterate τ.toRingEquiv hτ hτ' hn (fun x => ?_) x
  have := congrArg (fun e : completionAt K w ≃ₐ[ℚ_[p]] completionAt K w => e x) hτn
  simpa using this

/-- **A `ℚ_p`-algebra automorphism of `K_w` preserves the norm**, for every `p`, tame or wild:
`‖τ x‖ ≤ ‖x‖` for `τ` and for `τ⁻¹`. -/
lemma norm_algEquiv_completion_eq {w : FinitePlace K} (hw : residueChar w = (p : ℕ)) :
    letI := padicAlgebra hw
    ∀ (τ : completionAt K w ≃ₐ[ℚ_[p]] completionAt K w) (x : completionAt K w),
      ‖τ x‖ = ‖x‖ := by
  letI := padicAlgebra hw
  intro τ x
  refine le_antisymm (norm_algEquiv_completion_le p hw τ x) ?_
  have := norm_algEquiv_completion_le p hw τ.symm (τ x)
  rwa [AlgEquiv.symm_apply_apply] at this

/-- A `ℚ_p`-algebra automorphism of a factor `Factor K p v` (`v` over `p`) maps the class of
`y ∈ K_v` to the class of an element of `K_v` of norm at most `‖y‖`. -/
lemma exists_norm_le_algEquiv_factor {v : Place K} (h : IsOver K p v)
    (σ : Factor K p v ≃ₐ[ℚ_[p]] Factor K p v) (y : completionAt K (finPart K v)) :
    ∃ y' : completionAt K (finPart K v), factorMk p v y' = σ (factorMk p v y) ∧
      ‖y'‖ ≤ ‖y‖ := by
  letI := padicAlgebra h.residueChar_finPart
  set f := completionAlgEquivFactor p v h
  have hf : ∀ y, f y = factorMk p v y := fun y => rfl
  set τ : completionAt K (finPart K v) ≃ₐ[ℚ_[p]] completionAt K (finPart K v) :=
    f.trans (σ.trans f.symm)
  refine ⟨τ y, ?_, norm_algEquiv_completion_le p h.residueChar_finPart τ y⟩
  rw [← hf y, ← hf (τ y)]
  change f (f.symm (σ (f y))) = σ (f y)
  rw [f.apply_symm_apply]

/-- **A `ℚ_p`-algebra automorphism of a factor `Factor K p v` (`v` over `p`) preserves the norm
transported from `K_v`**: `σ(class of y)` is the class of an element of norm exactly `‖y‖` (the
factor is the completion `K_v`, `factorMk` is injective, so this element is unique). -/
lemma exists_norm_eq_algEquiv_factor {v : Place K} (h : IsOver K p v)
    (σ : Factor K p v ≃ₐ[ℚ_[p]] Factor K p v) (y : completionAt K (finPart K v)) :
    ∃ y' : completionAt K (finPart K v), factorMk p v y' = σ (factorMk p v y) ∧
      ‖y'‖ = ‖y‖ := by
  letI := padicAlgebra h.residueChar_finPart
  set f := completionAlgEquivFactor p v h
  have hf : ∀ y, f y = factorMk p v y := fun y => rfl
  set τ : completionAt K (finPart K v) ≃ₐ[ℚ_[p]] completionAt K (finPart K v) :=
    f.trans (σ.trans f.symm)
  refine ⟨τ y, ?_, norm_algEquiv_completion_eq p h.residueChar_finPart τ y⟩
  rw [← hf y, ← hf (τ y)]
  change f (f.symm (σ (f y))) = σ (f y)
  rw [f.apply_symm_apply]

lemma mapAlgHom_inclFactor (σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j)) (j : ι)
    (a : Factor K p (c j)) :
    mapAlgHom (.finite p) c σ (inclFactor p c j a) = inclFactor p c j (σ j a) := by
  classical
  unfold inclFactor
  rw [PiTensorProduct.singleAlgHom_apply, mapAlgHom_tprod, PiTensorProduct.singleAlgHom_apply]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- **A factorwise algebra automorphism moves the inclusion of `x ∈ K_w` to the inclusion of an
element of norm at most `‖x‖`.** -/
lemma exists_mapAlgHom_incl (σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j)) (j : ι)
    (hj : IsOver K p (c j)) (w : FinitePlace K) (h : c j = Place.finite w)
    (x : completionAt K w) :
    ∃ x' : completionAt K w, ‖x'‖ ≤ ‖x‖ ∧
      mapAlgHom (.finite p) c σ (incl p c j w h x) = incl p c j w h x' := by
  obtain ⟨y', hy', hn⟩ :=
    exists_norm_le_algEquiv_factor p hj (σ j) (completionCongr (eq_finPart h) x)
  refine ⟨(completionCongr (eq_finPart h)).symm y', ?_, ?_⟩
  · have h1 := norm_completionCongr (eq_finPart h) ((completionCongr (eq_finPart h)).symm y')
    rw [RingEquiv.apply_symm_apply] at h1
    rw [norm_completionCongr] at hn
    rw [← h1]
    exact hn
  · rw [incl_apply, incl_apply, mapAlgHom_inclFactor, RingEquiv.apply_symm_apply, hy']

/-- **`σ(incl_j x) = incl_j(x)·r` with `r` integral** (for `x ≠ 0`): the ratio `σ(x)/x` has norm
at most `1`. -/
lemma exists_mapAlgHom_incl_mul (σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j)) (j : ι)
    (hj : IsOver K p (c j)) (w : FinitePlace K) (h : c j = Place.finite w)
    {x : completionAt K w} (hx : x ≠ 0) :
    ∃ r ∈ integral p c,
      mapAlgHom (.finite p) c σ (incl p c j w h x) = incl p c j w h x * r := by
  obtain ⟨x', hx', hmap⟩ := exists_mapAlgHom_incl p σ j hj w h x
  refine ⟨incl p c j w h (x' / x), incl_mem_integral p c j w h _ ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hx)]
    exact hx'
  · rw [hmap, ← map_mul]
    congr 1
    field_simp

end Valuation

/-! ### The theta-region and its hull, for an arbitrary indeterminacy set `G` -/

section Hull

variable (p : Nat.Primes) (c : ι → Place K)

/-- **The theta-region of a packet for an indeterminacy set `G`**: the union of the images
`φ(s·⊗_j 𝓘_j)` over `φ ∈ G`. With `G = tensorAut p c` and `s = q^{j²}` this is the finite
theta-pilot component (`InitialThetaData.thetaFinite_eq`). -/
def thetaWith (G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c))
    (s : Tensor K (.finite p) c) : Set (Tensor K (.finite p) c) :=
  ⋃ φ ∈ G, φ '' (s • tensorLogShell p c)

variable {p c}

lemma subset_thetaWith {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hid : id ∈ G) (s : Tensor K (.finite p) c) :
    s • tensorLogShell p c ⊆ thetaWith p c G s := fun x hx =>
  Set.mem_iUnion₂.mpr ⟨id, hid, ⟨x, hx, rfl⟩⟩

lemma thetaWith_mono {G₁ G₂ : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (h : G₁ ⊆ G₂) (s : Tensor K (.finite p) c) : thetaWith p c G₁ s ⊆ thetaWith p c G₂ s :=
  Set.biUnion_subset_biUnion_left h

/-- **The theta-region for any indeterminacy set `G ⊆ latticeAut` containing the identity is
admissible** (bounded, open, positive finite Haar measure). -/
theorem thetaWith_admissible {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hG : G ⊆ latticeAut p c) (hid : id ∈ G) {s : Tensor K (.finite p) c} (hs : IsUnit s) :
    thetaWith p c G s ∈ LocalTheory.admissible K (.finite p) c := by
  obtain ⟨hb, ho, hpos⟩ := smul_tensorLogShell_bounded_open_pos p c s hs
  have hsub : s • tensorLogShell p c ⊆ thetaWith p c G s := subset_thetaWith hid s
  have hB : Bornology.IsBounded (thetaWith p c G s) :=
    (isBounded_iUnion_latticeAut p c hb).subset (Set.biUnion_subset_biUnion_left hG)
  have hopen : IsOpen (thetaWith p c G s) := by
    refine isOpen_biUnion fun φ hφ => ?_
    obtain ⟨e, rfl, -⟩ := hG hφ
    exact (LinearEquiv.toContinuousLinearEquiv e).toHomeomorph.isOpenMap _ ho
  refine ⟨?_, hB.isCompact_closure, hopen.measurableSet,
    lt_of_lt_of_le hpos (measure_mono hsub), ?_⟩
  · obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨x, hsub hx⟩
  · exact lt_of_le_of_lt (measure_mono subset_closure) hB.isCompact_closure.measure_lt_top

/-- **The hull of the theta-region** `⋃_{φ ∈ G} φ(s·⊗𝓘)` is `s·hull(⊗𝓘)` as soon as every
image `φ(s·⊗𝓘)`, `φ ∈ G`, lies in `s·hull(⊗𝓘)` (and `G ⊆ latticeAut` contains the identity).
This is the common mechanism behind all vanishing results below. -/
theorem leastHull_thetaWith_eq {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hG : G ⊆ latticeAut p c) (hid : id ∈ G) {s : Tensor K (.finite p) c} (hs : IsUnit s)
    (H : ∀ φ ∈ G, φ '' (s • tensorLogShell p c) ⊆
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) :
    LocalTheory.leastHull (.finite p) c (thetaWith p c G s) =
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  have hsh : tensorLogShell p c ∈ LocalTheory.admissible K (.finite p) c :=
    LocalTheory.shell_admissible p c
  have hθ := thetaWith_admissible hG hid hs
  obtain ⟨a, ha, -, heq⟩ := LocalTheory.exists_leastHull_eq hsh
  refine Set.Subset.antisymm ?_ ?_
  · have hU : thetaWith p c G s ⊆ (s * a) • integral p c := by
      refine Set.iUnion₂_subset fun φ hφ => ?_
      have := H φ hφ
      rw [heq, smul_smul] at this
      exact this
    have := LocalTheory.leastHull_subset (hs.mul ha) hU
    rw [heq, smul_smul]
    exact this
  · rw [← LocalTheory.leastHull_units_smul hs hsh]
    exact LocalTheory.leastHull_mono (subset_thetaWith hid s) hθ

/-- The hull `a·(R_I)^∼` of the tensor product of the log-shells is a module over `(R_I)^∼`. -/
lemma mul_mem_leastHull_shell {r o : Tensor K (.finite p) c} (hr : r ∈ integral p c)
    (ho : o ∈ LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) :
    r * o ∈ LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  obtain ⟨a, -, -, heq⟩ := LocalTheory.exists_leastHull_eq (LocalTheory.shell_admissible p c)
  rw [heq] at ho ⊢
  obtain ⟨o', ho', rfl⟩ := ho
  exact ⟨r * o', mul_mem_integral p c hr ho', by simp only [smul_eq_mul]; ring⟩

lemma padicInt_smul_mem_leastHull_shell (a : ℤ_[p]) {o : Tensor K (.finite p) c}
    (ho : o ∈ LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) :
    ((a : ℤ_[p]) : ℚ_[p]) • o ∈ LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  have h : algebraMap ℤ_[p] (Tensor K (.finite p) c) a ∈ integral p c :=
    (integralClosure ℤ_[p] (Tensor K (.finite p) c)).algebraMap_mem a
  have := mul_mem_leastHull_shell h ho
  rw [algebraMap_padicInt_apply, ← Algebra.smul_def] at this
  exact this

/-- **Scalars `ℤ_p^×` never enlarge the hull, for every unit `s`**: `u·(s·⊗𝓘) = s·(u·⊗𝓘)
= s·⊗𝓘`. -/
theorem unitScalarAut_image_subset (s : Tensor K (.finite p) c) :
    ∀ φ ∈ unitScalarAut p c, φ '' (s • tensorLogShell p c) ⊆
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  rintro φ ⟨u, hu⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hy' : ((u : ℤ_[p]) : ℚ_[p]) • y ∈ tensorLogShell p c := by
    rw [← padicInt_smul_def]
    exact Submodule.smul_mem _ _ hy
  refine ⟨((u : ℤ_[p]) : ℚ_[p]) • y, LocalTheory.subset_leastHull
    (LocalTheory.shell_admissible p c) hy', ?_⟩
  beta_reduce
  rw [hu, smul_eq_mul, smul_eq_mul, mul_smul_comm]

/-- The tensor product of the log-shells is preserved by every `⊗_j σ_j`. -/
lemma mapAlgHom_image_tensorLogShell_subset
    (σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j)) :
    mapAlgHom (.finite p) c σ '' tensorLogShell p c ⊆ tensorLogShell p c :=
  mapAlgHom_image_span_subset p σ (fun j => factorLogShell p (c j))
    (fun j => algEquiv_image_factorLogShell_subset p (c j) (σ j))

/-- An element `s` of the packet is **field-stable** if every `⊗_j σ_j` moves it by an integral
factor: `σ(s) = s·r` with `r ∈ (R_I)^∼`. -/
def FieldStable (s : Tensor K (.finite p) c) : Prop :=
  ∀ σ : ∀ j, Factor K p (c j) ≃ₐ[ℚ_[p]] Factor K p (c j),
    ∃ r ∈ integral p c, mapAlgHom (.finite p) c σ s = s * r

/-- **Inclusions of nonzero elements of a factor over `p` are field-stable.** -/
theorem fieldStable_incl (j : ι) (hj : IsOver K p (c j)) (w : FinitePlace K)
    (h : c j = Place.finite w) {x : completionAt K w} (hx : x ≠ 0) :
    FieldStable (incl p c j w h x) := fun σ => exists_mapAlgHom_incl_mul p σ j hj w h hx

/-- **The images of `s·⊗𝓘` under the mixed tier stay in `s·hull(⊗𝓘)`** for a field-stable `s`. -/
theorem fieldUnitAut_image_subset {s : Tensor K (.finite p) c} (hs : FieldStable s) :
    ∀ φ ∈ fieldUnitAut p c, φ '' (s • tensorLogShell p c) ⊆
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  rintro φ ⟨u, _, ⟨σ, rfl⟩, hφ⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨r, hr, hσs⟩ := hs σ
  have hσy : mapAlgHom (.finite p) c σ y ∈
      LocalTheory.leastHull (.finite p) c (tensorLogShell p c) :=
    LocalTheory.subset_leastHull (LocalTheory.shell_admissible p c)
      (mapAlgHom_image_tensorLogShell_subset σ ⟨y, hy, rfl⟩)
  refine ⟨((u : ℤ_[p]) : ℚ_[p]) • (r * mapAlgHom (.finite p) c σ y),
    padicInt_smul_mem_leastHull_shell _ (mul_mem_leastHull_shell hr hσy), ?_⟩
  beta_reduce
  rw [hφ, smul_eq_mul, smul_eq_mul, map_mul, hσs, mul_assoc, mul_smul_comm]

end Hull

end Tiers


/-! ### Generalizing `ScalarScale`: scaling elements that act on the shell like a scalar -/

section Generalized

variable {p : Nat.Primes} {c : ι → Place K}

lemma algebraMap_smul_set_eq (t : ℚ_[p]) (S : Set (Tensor K (.finite p) c)) :
    algebraMap ℚ_[p] (Tensor K (.finite p) c) t • S = t • S := by
  ext x
  simp only [Set.mem_smul_set, smul_eq_mul, Algebra.smul_def]

/-- **If `s·⊗𝓘 = t·⊗𝓘` for a rational scalar `t ∈ ℚ_p`, the theta-region of any indeterminacy
set `G ⊆ latticeAut` containing the identity is `s·⊗𝓘`**: the lattice automorphisms map the
`ℚ_p`-scaled shell `t·⊗𝓘` onto itself. No commutation of `φ` with `s` is needed. -/
theorem thetaWith_eq_smul_shell {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hG : G ⊆ latticeAut p c) (hid : id ∈ G) {s : Tensor K (.finite p) c} (t : ℚ_[p])
    (hst : s • tensorLogShell p c = algebraMap ℚ_[p] (Tensor K (.finite p) c) t •
      tensorLogShell p c) :
    thetaWith p c G s = s • tensorLogShell p c := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun φ hφ => ?_) (subset_thetaWith hid s)
  rw [hst, algebraMap_smul_set_eq, image_smul_tensorLogShell (hG hφ) t]

/-- **The hull of the theta-region is `s·hull(⊗𝓘)`** if `s·⊗𝓘 = t·⊗𝓘` for some `t ∈ ℚ_p`. -/
theorem leastHull_thetaWith_eq_of_smul_shell_eq
    {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hG : G ⊆ latticeAut p c) (hid : id ∈ G) {s : Tensor K (.finite p) c} (hs : IsUnit s)
    (t : ℚ_[p])
    (hst : s • tensorLogShell p c = algebraMap ℚ_[p] (Tensor K (.finite p) c) t •
      tensorLogShell p c) :
    LocalTheory.leastHull (.finite p) c (thetaWith p c G s) =
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  rw [thetaWith_eq_smul_shell hG hid t hst]
  exact LocalTheory.leastHull_units_smul hs (LocalTheory.shell_admissible p c)

/-- **A sandwich criterion**: if `s·⊗𝓘 ⊆ t·⊗𝓘 ⊆ s·hull(⊗𝓘)` for some `t ∈ ℚ_p`, then the hull of
the theta-region is `s·hull(⊗𝓘)`. (The equality `s·⊗𝓘 = t·⊗𝓘` of
`leastHull_thetaWith_eq_of_smul_shell_eq` is the special case where both inclusions are
equalities.) -/
theorem leastHull_thetaWith_eq_of_sandwich
    {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hG : G ⊆ latticeAut p c) (hid : id ∈ G) {s : Tensor K (.finite p) c} (hs : IsUnit s)
    (t : ℚ_[p]) (h₁ : s • tensorLogShell p c ⊆ t • tensorLogShell p c)
    (h₂ : t • tensorLogShell p c ⊆
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) :
    LocalTheory.leastHull (.finite p) c (thetaWith p c G s) =
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  refine leastHull_thetaWith_eq hG hid hs fun φ hφ => ?_
  refine (Set.image_mono h₁).trans ?_
  rw [image_smul_tensorLogShell (hG hφ) t]
  exact h₂

/-- **`(algebraMap t · u)·⊗𝓘 = t·⊗𝓘` if `u·⊗𝓘 = ⊗𝓘`.** -/
lemma smul_shell_eq_of_mul_stabilizer (t : ℚ_[p]) {u : Tensor K (.finite p) c}
    (hu : u • tensorLogShell p c = tensorLogShell p c) :
    (algebraMap ℚ_[p] (Tensor K (.finite p) c) t * u) • tensorLogShell p c =
      algebraMap ℚ_[p] (Tensor K (.finite p) c) t • tensorLogShell p c := by
  rw [mul_smul, hu]

lemma smul_integral_eq_of_inv {u u' : Tensor K (.finite p) c} (hu : u ∈ integral p c)
    (hu' : u' ∈ integral p c) (huu' : u * u' = 1) : u • integral p c = integral p c := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact mul_mem_integral p c hu hy
  · refine ⟨u' * x, mul_mem_integral p c hu' hx, ?_⟩
    beta_reduce
    rw [smul_eq_mul, ← mul_assoc, huu', one_mul]

lemma isClosed_tensorLogShell : IsClosed (tensorLogShell p c) := by
  let G : AddSubgroup (Tensor K (.finite p) c) :=
    (Submodule.span ℤ_[p] (logShellSet p c)).toAddSubgroup
  change IsClosed (G : Set (Tensor K (.finite p) c))
  exact AddSubgroup.isClosed_of_isOpen G (isOpen_tensorLogShell p c)

lemma isCompact_tensorLogShell : IsCompact (tensorLogShell p c) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_tensorLogShell (isBounded_tensorLogShell p c)

/-- A proper closed subset of an open set, of finite Haar measure, has strictly smaller Haar
measure (the difference is a nonempty open set). -/
lemma haar_lt_of_ssubset {A B : Set (Tensor K (.finite p) c)} (hA : IsClosed A)
    (hB : IsOpen B) (hAB : A ⊆ B) (hne : A ≠ B) (hfin : haar (.finite p) c A ≠ ⊤) :
    haar (.finite p) c A < haar (.finite p) c B := by
  obtain ⟨x, hxB, hxA⟩ : ∃ x ∈ B, x ∉ A := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm hAB h)
  have hopen : IsOpen (B \ A) := hB.sdiff hA
  have hpos : 0 < haar (.finite p) c (B \ A) := hopen.measure_pos _ ⟨x, hxB, hxA⟩
  have h1 := measure_add_sdiff (μ := haar (.finite p) c) hA.measurableSet.nullMeasurableSet B
  rw [Set.union_eq_self_of_subset_left hAB] at h1
  rw [← h1]
  exact ENNReal.lt_add_right hfin hpos.ne'

/-- A closed subset of an open set of no smaller finite Haar measure is the open set. -/
lemma eq_of_subset_of_haar_le {A B : Set (Tensor K (.finite p) c)} (hA : IsClosed A)
    (hB : IsOpen B) (hAB : A ⊆ B) (hfin : haar (.finite p) c A ≠ ⊤)
    (hle : haar (.finite p) c B ≤ haar (.finite p) c A) : A = B := by
  by_contra hne
  exact absurd hle (not_le.mpr (haar_lt_of_ssubset hA hB hAB hne hfin))

/-- **A unit of the maximal order that maps `⊗𝓘` into itself stabilizes it**: the Haar measure
of `u·⊗𝓘` is that of `⊗𝓘` (the modulus of `u` is `1` since `u·(R_I)^∼ = (R_I)^∼`), and `u·⊗𝓘` is
closed in the open set `⊗𝓘`. -/
theorem smul_tensorLogShell_eq_of_subset (u : (Tensor K (.finite p) c)ˣ)
    (hu : (u : Tensor K (.finite p) c) ∈ integral p c)
    (hu' : ((u⁻¹ : (Tensor K (.finite p) c)ˣ) : Tensor K (.finite p) c) ∈ integral p c)
    (h : (u : Tensor K (.finite p) c) • tensorLogShell p c ⊆ tensorLogShell p c) :
    (u : Tensor K (.finite p) c) • tensorLogShell p c = tensorLogShell p c := by
  have hint : (u : Tensor K (.finite p) c) • integral p c = integral p c :=
    smul_integral_eq_of_inv hu hu' (Units.mul_inv u)
  have hlog := log_unitModulus_eq_zero_of_smul_eq u hint
  have hmod : (unitModulus p c u : ℝ) = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (NNReal.coe_pos.mpr distribHaarChar_pos) hlog
  have hmod' : unitModulus p c u = 1 := NNReal.coe_eq_one.mp hmod
  have hmeas : haar (.finite p) c ((u : Tensor K (.finite p) c) • tensorLogShell p c) =
      haar (.finite p) c (tensorLogShell p c) := by
    rw [haar_units_smul, hmod', ENNReal.coe_one, one_mul]
  refine eq_of_subset_of_haar_le ?_ (isOpen_tensorLogShell p c) h ?_ hmeas.ge
  · exact (isCompact_smul _ isCompact_tensorLogShell).isClosed
  · rw [hmeas]
    exact (isCompact_tensorLogShell.measure_lt_top).ne

/-- **`incl_j (ι_p t) = t`**: the inclusion of the image of `t ∈ ℚ_p` in the `j`-th factor is the
scalar `t`, for an arbitrary finite place `w` over `p` (the proof of `incl_padicEmb` only needs
the `j`-th factor to lie over `p`, and works at any place `w`, not only at `finPart`). -/
lemma incl_padicEmb' (j : ι) (w : FinitePlace K) (h : c j = Place.finite w)
    (hw : residueChar w = (p : ℕ)) (t : ℚ_[p]) :
    incl p c j w h (padicEmb hw t) = algebraMap ℚ_[p] (Tensor K (.finite p) c) t := by
  obtain rfl : w = finPart K (c j) := eq_finPart h
  have hj : IsOver K p (c j) := ⟨_, h, hw⟩
  rw [incl_apply]
  change inclFactor p c j (factorMk p (c j) (padicEmb hw t)) = _
  rw [← algebraMap_factor_apply_of_isOver p (c j) hj, AlgHom.commutes]

/-- **In an unramified factor every element is a rational power of `p` times a unit**:
`incl_j x = p^m · incl_j ε` with `ε` and `ε⁻¹` integral (`ram_w = 1`, so that `p` is a
uniformizer of `K_w`). -/
lemma exists_incl_eq_padic_zpow_mul (j : ι) (w : FinitePlace K) (h : c j = Place.finite w)
    (hw : residueChar w = (p : ℕ)) (hunr : ramIdx K w = 1) {x : completionAt K w}
    (hx : x ≠ 0) :
    ∃ (m : ℤ) (ε : completionAt K w), ε ≠ 0 ∧ ‖ε‖ ≤ 1 ∧ ‖ε⁻¹‖ ≤ 1 ∧
      incl p c j w h x =
        algebraMap ℚ_[p] (Tensor K (.finite p) c) ((((p : ℕ) : ℚ_[p])) ^ m) * incl p c j w h ε := by
  have hvp : Valued.v (((p : ℕ) : completionAt K w)) = WithZero.exp (-1 : ℤ) := by
    have := valued_residueChar w
    rw [hunr, hw, Nat.cast_one, map_natCast] at this
    simpa using this
  have hP : (((p : ℕ) : completionAt K w)) ≠ 0 := by
    have : ((p : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have h2 := (map_ne_zero_iff _ (algebraMap K (completionAt K w)).injective).mpr this
    rwa [map_natCast] at h2
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v x = WithZero.exp m :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  set ε : completionAt K w := x * ((p : ℕ) : completionAt K w) ^ m with hε
  have hε0 : ε ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hP)
  have hvε : Valued.v ε = 1 := by
    rw [hε, map_mul, map_zpow₀, hvp, hm, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  refine ⟨-m, ε, hε0, ?_, ?_, ?_⟩
  · rw [Valued.toNormedField.norm_le_one_iff, hvε]
  · rw [Valued.toNormedField.norm_le_one_iff, map_inv₀, hvε, inv_one]
  · have hxε : x = ε * padicEmb hw ((((p : ℕ) : ℚ_[p])) ^ (-m)) := by
      rw [map_zpow₀, map_natCast, hε, mul_assoc, ← zpow_add₀ hP]
      simp
    conv_lhs => rw [hxε]
    rw [map_mul, incl_padicEmb' j w h hw, mul_comm]

/-- A strictly smaller Haar measure gives a strictly smaller log-volume (packet over `p`). -/
lemma componentVol_lt_of_haar_lt (hc : ∀ j, IsOver K p (c j)) {A B : Set (Tensor K (.finite p) c)}
    (hApos : 0 < haar (.finite p) c A) (hlt : haar (.finite p) c A < haar (.finite p) c B)
    (hBfin : haar (.finite p) c B ≠ ⊤) :
    componentVol (.finite p) c A < componentVol (.finite p) c B := by
  have hAfin : haar (.finite p) c A ≠ ⊤ := (hlt.trans_le le_top).ne
  unfold componentVol
  have hn : (0 : ℝ) < Module.finrank (baseField (.finite p)) (Tensor K (.finite p) c) := by
    exact_mod_cast finrank_tensor_finite_pos p hc
  refine div_lt_div_of_pos_right ?_ hn
  refine Real.log_lt_log
    (div_pos (ENNReal.toReal_pos hApos.ne' hAfin) toReal_haar_integralAt_pos) ?_
  exact div_lt_div_of_pos_right (ENNReal.toReal_strict_mono hBfin hlt) toReal_haar_integralAt_pos

/-- **The (Ind2)-enlargement of the hull is exactly the failure of containment**: the
log-volume of the hull of the theta-region `⋃_{φ ∈ G} φ(s·⊗𝓘)` equals that of `s·hull(⊗𝓘)` if
and only if every image `φ(s·⊗𝓘)`, `φ ∈ G`, lies in `s·hull(⊗𝓘)`. -/
theorem componentVol_leastHull_thetaWith_eq_iff
    {G : Set (Tensor K (.finite p) c → Tensor K (.finite p) c)}
    (hG : G ⊆ latticeAut p c) (hid : id ∈ G) {s : Tensor K (.finite p) c} (hs : IsUnit s)
    (hc : ∀ j, IsOver K p (c j)) :
    componentVol (.finite p) c (LocalTheory.leastHull (.finite p) c (thetaWith p c G s)) =
        componentVol (.finite p) c
          (s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) ↔
      ∀ φ ∈ G, φ '' (s • tensorLogShell p c) ⊆
        s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  constructor
  · intro h
    have hsh : tensorLogShell p c ∈ LocalTheory.admissible K (.finite p) c :=
      LocalTheory.shell_admissible p c
    have hθ := thetaWith_admissible hG hid hs
    obtain ⟨a, ha, -, heqa⟩ := LocalTheory.exists_leastHull_eq hsh
    obtain ⟨b, hb, -, heqb⟩ := LocalTheory.exists_leastHull_eq hθ
    have hAB : s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) ⊆
        LocalTheory.leastHull (.finite p) c (thetaWith p c G s) := by
      rw [← LocalTheory.leastHull_units_smul hs hsh]
      exact LocalTheory.leastHull_mono (subset_thetaWith hid s) hθ
    have hEq : s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) =
        LocalTheory.leastHull (.finite p) c (thetaWith p c G s) := by
      by_contra hne
      have hA : IsClosed (s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) := by
        rw [heqa, smul_smul]
        exact (isCompact_smul_integralAt (vQ := .finite p) (c := c) (s * a)).isClosed
      have hB : IsOpen (LocalTheory.leastHull (.finite p) c (thetaWith p c G s)) := by
        rw [heqb]
        exact isOpen_smul_of_isUnit (vQ := .finite p) hb (isOpen_integral p c)
      have hApos : 0 < haar (.finite p) c
          (s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) := by
        rw [← LocalTheory.leastHull_units_smul hs hsh]
        exact LocalConstruct.admissible_haar_pos
          (LocalTheory.leastHull_admissible (LocalConstruct.units_smul_mem_admissible hs hsh))
      have hBfin := LocalConstruct.admissible_haar_lt_top (LocalTheory.leastHull_admissible hθ)
      have hAfin : haar (.finite p) c
          (s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c)) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hAB) hBfin).ne
      have hlt := haar_lt_of_ssubset hA hB hAB hne hAfin
      have hcv := componentVol_lt_of_haar_lt hc hApos hlt hBfin.ne
      exact (ne_of_lt hcv) h.symm
    intro φ hφ
    calc φ '' (s • tensorLogShell p c) ⊆ thetaWith p c G s := fun x hx =>
          Set.mem_iUnion₂.mpr ⟨φ, hφ, hx⟩
      _ ⊆ LocalTheory.leastHull (.finite p) c (thetaWith p c G s) :=
          LocalTheory.subset_leastHull hθ
      _ = s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := hEq.symm
  · intro H
    rw [leastHull_thetaWith_eq hG hid hs H]

end Generalized

/-! ### The (Ind2)-term for an arbitrary indeterminacy set -/

section InitialData

open Wall

variable (D : InitialThetaData.{0})

noncomputable section

/-- **The (Ind2)-term for the indeterminacy set `G`**: the enlargement
`μ^log(hull(⋃_{φ ∈ G} φ(q^{j²}·⊗𝓘))) − μ^log(q^{j²}·hull(⊗𝓘))` of the hull by the images of the
theta-scaled shell under `G`. For `G = tensorAut` it is `ind2Term`
(`ind2Term_eq_ind2TermWith`). -/
def ind2TermWith (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (G : Set (LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
      LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))) : ℝ :=
  LocalTheory.componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
        (thetaWith p (LocalTheory.tuple D.placeSect _ c) G (D.scaleElt (nC D) i p c))) -
    LocalTheory.componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (D.scaleElt (nC D) i p c •
        LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)))

variable {D}

/-- `thetaWith` for `tensorAut` is the finite theta-pilot component. -/
lemma thetaWith_tensorAut_eq (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    thetaWith p (LocalTheory.tuple D.placeSect _ c) (tensorAut p _) (D.scaleElt (nC D) i p c) =
      D.thetaComponent (nC D) i (.finite p) c := by
  change _ = D.thetaFinite (nC D) i p c
  rw [D.thetaFinite_eq]
  rfl

/-- **`ind2Term` is `ind2TermWith` for the full class `tensorAut`.** -/
theorem ind2Term_eq_ind2TermWith (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c = ind2TermWith D i p c (tensorAut p _) := by
  unfold ind2Term ind2TermWith
  rw [thetaWith_tensorAut_eq]

theorem ind2TermWith_nonneg (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    {G : Set (LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
      LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))}
    (hG : G ⊆ latticeAut p _) (hid : id ∈ G) : 0 ≤ ind2TermWith D i p c G := by
  have hs := D.isUnit_scaleElt _ i p c
  have hsh := LocalTheory.shell_admissible p (LocalTheory.tuple D.placeSect _ c)
  have hθ := thetaWith_admissible hG hid hs
  refine sub_nonneg.mpr (LocalConstruct.componentVol_le_of_subset ?_ ?_ ?_)
  · rw [← LocalTheory.leastHull_units_smul hs hsh]
    exact LocalTheory.leastHull_mono (subset_thetaWith hid _) hθ
  · rw [← LocalTheory.leastHull_units_smul hs hsh]
    exact LocalConstruct.admissible_haar_pos
      (LocalTheory.leastHull_admissible (LocalConstruct.units_smul_mem_admissible hs hsh))
  · exact LocalConstruct.admissible_haar_lt_top (LocalTheory.leastHull_admissible hθ)

/-- **Monotonicity of the (Ind2)-term in the indeterminacy set.** -/
theorem ind2TermWith_mono (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    {G₁ G₂ : Set (LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
      LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))}
    (h : G₁ ⊆ G₂) (h₂ : G₂ ⊆ latticeAut p _) (hid : id ∈ G₁) :
    ind2TermWith D i p c G₁ ≤ ind2TermWith D i p c G₂ := by
  have hs := D.isUnit_scaleElt _ i p c
  have hθ₁ := thetaWith_admissible (h.trans h₂) (hid) hs
  have hθ₂ := thetaWith_admissible h₂ (h hid) hs
  unfold ind2TermWith
  refine sub_le_sub ?_ le_rfl
  refine LocalConstruct.componentVol_le_of_subset
    (LocalTheory.leastHull_mono (thetaWith_mono h _) hθ₂)
    (LocalConstruct.admissible_haar_pos (LocalTheory.leastHull_admissible hθ₁))
    (LocalConstruct.admissible_haar_lt_top (LocalTheory.leastHull_admissible hθ₂))

/-- **The (Ind2)-term vanishes as soon as every image `φ(q^{j²}·⊗𝓘)`, `φ ∈ G`, lies in
`q^{j²}·hull(⊗𝓘)`.** -/
theorem ind2TermWith_eq_zero_of_image_subset (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    {G : Set (LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
      LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))}
    (hG : G ⊆ latticeAut p _) (hid : id ∈ G)
    (H : ∀ φ ∈ G, φ '' (D.scaleElt (nC D) i p c •
        LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) ⊆
      D.scaleElt (nC D) i p c • LocalTheory.leastHull (.finite p)
        (LocalTheory.tuple D.placeSect _ c)
        (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) :
    ind2TermWith D i p c G = 0 := by
  unfold ind2TermWith
  rw [leastHull_thetaWith_eq hG hid (D.isUnit_scaleElt _ i p c) H, sub_self]

/-- The scaling element `q^{j²}` is field-stable: it is the inclusion of a nonzero element of one
factor. -/
theorem fieldStable_scaleElt (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    FieldStable (D.scaleElt (nC D) i p c) := by
  unfold InitialThetaData.scaleElt InitialThetaData.scaleEltAt
  exact fieldStable_incl _ (LocalTheory.tuple_isOver D.placeSect p c _) _ _
    (pow_ne_zero _ (D.qroot_ne_zero _))

/-- **`ℤ_p^×`-scalars: `ind2TermWith unitScalarAut = 0` at every prime.** -/
theorem ind2TermWith_unitScalarAut_eq_zero (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2TermWith D i p c (unitScalarAut p _) = 0 :=
  ind2TermWith_eq_zero_of_image_subset i p c (unitScalarAut_subset_latticeAut)
    (id_mem_unitScalarAut p _) fun φ hφ => unitScalarAut_image_subset _ φ hφ

/-- **Field automorphisms: `ind2TermWith fieldAut = 0` at every finite prime**, tame or wild,
`p = 2` or odd, ramified or unramified, bad or good. -/
theorem ind2TermWith_fieldAut_eq_zero (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2TermWith D i p c (fieldAut p _) = 0 :=
  ind2TermWith_eq_zero_of_image_subset i p c (fieldAut_subset_latticeAut)
    (id_mem_fieldAut p _) fun φ hφ =>
      fieldUnitAut_image_subset (fieldStable_scaleElt i p c) φ (fieldAut_subset_fieldUnitAut hφ)

/-- **The mixed tier `ℤ_p^×`-scalars ∘ field automorphisms: `ind2TermWith = 0`.** -/
theorem ind2TermWith_fieldUnitAut_eq_zero (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2TermWith D i p c (fieldUnitAut p _) = 0 :=
  ind2TermWith_eq_zero_of_image_subset i p c (fieldUnitAut_subset_latticeAut)
    (id_mem_fieldUnitAut p _) (fieldUnitAut_image_subset (fieldStable_scaleElt i p c))

/-- **Ordering of the (Ind2)-terms along the tiers**: the mixed tier lies below `tensorAut`, which
lies below `latticeAut`. -/
theorem ind2TermWith_fieldUnitAut_le_ind2Term (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2TermWith D i p c (fieldUnitAut p _) ≤ ind2Term D i p c := by
  haveI : Nonempty (InitialThetaData.Lab (nC D) i) := ⟨InitialThetaData.distinguished _ i⟩
  rw [ind2Term_eq_ind2TermWith]
  exact ind2TermWith_mono i p c fieldUnitAut_subset_tensorAut (tensorAut_subset_latticeAut p _)
    (id_mem_fieldUnitAut p _)

theorem ind2Term_le_ind2TermWith_latticeAut (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c ≤ ind2TermWith D i p c (latticeAut p _) := by
  rw [ind2Term_eq_ind2TermWith]
  exact ind2TermWith_mono i p c (tensorAut_subset_latticeAut p _) subset_rfl (id_mem_tensorAut p _)

end

end InitialData

/-! ### Generalized `ScalarScale` at the initial Θ-data -/

section GeneralizedData

open Wall

variable {D : InitialThetaData.{0}}

noncomputable section

/-- **Generalization of `ScalarScale`.** If the scaling element is a rational scalar times an
element `u` of the maximal order that is invertible there and maps `⊗𝓘` into itself, then every
(Ind2)-term for an indeterminacy set `G ⊆ latticeAut` containing the identity vanishes. This does
not need `D.scaleElt ∈ range (algebraMap ℚ_[p] _)` (`ScalarScale`); the case `u = 1` is
`ind2Term_eq_zero_of_scalarScale`. -/
theorem ind2TermWith_eq_zero_of_scaleElt_eq_mul (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    {G : Set (LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
      LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))}
    (hG : G ⊆ latticeAut p _) (hid : id ∈ G) (t : ℚ_[p])
    (u u' : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))
    (hs : D.scaleElt (nC D) i p c = algebraMap ℚ_[p] _ t * u)
    (hu : u ∈ integral p _) (hu' : u' ∈ integral p _) (huu' : u * u' = 1)
    (hsub : u • tensorLogShell p (LocalTheory.tuple D.placeSect _ c) ⊆
      tensorLogShell p (LocalTheory.tuple D.placeSect _ c)) :
    ind2TermWith D i p c G = 0 := by
  have hunit : IsUnit u := ⟨⟨u, u', huu', by rw [mul_comm]; exact huu'⟩, rfl⟩
  have hstab : u • tensorLogShell p (LocalTheory.tuple D.placeSect _ c) =
      tensorLogShell p (LocalTheory.tuple D.placeSect _ c) := by
    obtain ⟨U, rfl⟩ := hunit
    refine smul_tensorLogShell_eq_of_subset U hu ?_ hsub
    have : (↑U⁻¹ : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)) = u' :=
      (Units.inv_eq_of_mul_eq_one_right huu')
    rw [this]
    exact hu'
  unfold ind2TermWith
  rw [leastHull_thetaWith_eq_of_smul_shell_eq hG hid (D.isUnit_scaleElt _ i p c) t
    (by rw [hs]; exact smul_shell_eq_of_mul_stabilizer t hstab), sub_self]

/-- **`ind2Term = 0` for a scaling element `p^k · u`** (or any rational scalar `t` times `u`),
with `u` a unit of the maximal order mapping `⊗𝓘` into itself — without
`D.scaleElt ∈ range (algebraMap ℚ_[p] _)`. -/
theorem ind2Term_eq_zero_of_scaleElt_eq_mul (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) (t : ℚ_[p])
    (u u' : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))
    (hs : D.scaleElt (nC D) i p c = algebraMap ℚ_[p] _ t * u)
    (hu : u ∈ integral p _) (hu' : u' ∈ integral p _) (huu' : u * u' = 1)
    (hsub : u • tensorLogShell p (LocalTheory.tuple D.placeSect _ c) ⊆
      tensorLogShell p (LocalTheory.tuple D.placeSect _ c)) :
    ind2Term D i p c = 0 := by
  rw [ind2Term_eq_ind2TermWith]
  exact ind2TermWith_eq_zero_of_scaleElt_eq_mul i p c (tensorAut_subset_latticeAut p _)
    (id_mem_tensorAut p _) t u u' hs hu hu' huu' hsub

/-- **`ScalarScale` is the case `u = 1`.** -/
theorem ind2Term_eq_zero_of_scalarScale' (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (h : ScalarScale D i p c) : ind2Term D i p c = 0 := by
  obtain ⟨t, ht⟩ := h
  exact ind2Term_eq_zero_of_scaleElt_eq_mul i p c t 1 1 (by rw [ht, mul_one])
    (one_mem_integral p _) (one_mem_integral p _) (mul_one 1) (by rw [one_smul])

/-- **`ScalarScale` from the `2ℓ`-th root of the Tate parameter** (bridging the place `sectPlace`
to `finPart`): if the scaling root `q_{v_j}^{j²} ∈ K_{v_j}` is the image `ι_p(t)` of a `t ∈ ℚ_p`
under the embedding `padicEmb`, the scaling element is the scalar `t`
(`incl_padicEmb'`, valid at an arbitrary finite place `w ∣ p`). -/
theorem scalarScale_of_qroot (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) (t : ℚ_[p])
    (ht : D.qroot (LocalTheory.sectPlace D.placeSect
        (c (InitialThetaData.distinguished (nC D) i))) ^ (i.1 + 1) ^ 2 =
      padicEmb (LocalTheory.residueChar_sectPlace D.placeSect
        (c (InitialThetaData.distinguished (nC D) i))) t) :
    ScalarScale D i p c := by
  refine ⟨t, ?_⟩
  unfold InitialThetaData.scaleElt InitialThetaData.scaleEltAt
  rw [ht]
  exact incl_padicEmb' _ _ _ _ _

/-- **Odd unramified primes (all places over `p`)**: if `p` is odd and every place of `K` over
`p` is unramified, then `p` is a uniformizer of each factor, so `q^{j²} = p^m · ε` with `ε` an
integral unit, `⊗𝓘 = (R_I)^∼` (`shell_eq_integral`), and `ε·(R_I)^∼ = (R_I)^∼`: the scaling
element acts on the shell like `p^m`, giving `ind2Term = 0`. Note: by
`Ind2Orbit.ell_dvd_ramIdx_of_bad`, `D.ℓ ∣ ramIdx D.Kt v` at every bad place `v`, so `hunr`
across all places over `p` rules out `p ∈ D.badChars`; for a single good place above a
mixed-profile bad prime, use `Ind2Orbit.ind2Term_eq_zero_of_unramified`. -/
theorem ind2Term_eq_zero_of_odd_unramified (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hodd : Odd (p : ℕ))
    (hunr : ∀ w : FinitePlace D.Kt, residueChar w = p → ramIdx D.Kt w = 1) :
    ind2Term D i p c = 0 := by
  set l := InitialThetaData.distinguished (nC D) i
  have hc := LocalTheory.tuple_isOver D.placeSect p c
  have hunr' : ∀ j w, LocalTheory.tuple D.placeSect _ c j = Place.finite w →
      ramIdx D.Kt w = 1 := by
    intro j w hw
    obtain ⟨w', hw', hres⟩ := hc j
    rw [hw] at hw'
    cases Sum.inl.inj hw'
    exact hunr w hres
  have hshell : tensorLogShell p (LocalTheory.tuple D.placeSect _ c) =
      integral p (LocalTheory.tuple D.placeSect _ c) :=
    LocalTheory.shell_eq_integral D.Kt p _ hc hodd hunr'
  obtain ⟨m, ε, hε0, hε, hε', hdec⟩ := exists_incl_eq_padic_zpow_mul
    (p := p) (c := LocalTheory.tuple D.placeSect _ c) l
    (LocalTheory.sectPlace D.placeSect (c l)) (LocalTheory.tuple_finite D.placeSect c l)
    (LocalTheory.residueChar_sectPlace D.placeSect (c l))
    (hunr _ (LocalTheory.residueChar_sectPlace D.placeSect (c l)))
    (pow_ne_zero ((i.1 + 1) ^ 2) (D.qroot_ne_zero _))
  have hu : incl p (LocalTheory.tuple D.placeSect _ c) l (LocalTheory.sectPlace D.placeSect (c l))
      (LocalTheory.tuple_finite D.placeSect c l) ε ∈
      integral p (LocalTheory.tuple D.placeSect _ c) := incl_mem_integral p _ l _ _ ε hε
  have hu' : incl p (LocalTheory.tuple D.placeSect _ c) l (LocalTheory.sectPlace D.placeSect (c l))
      (LocalTheory.tuple_finite D.placeSect c l) ε⁻¹ ∈
      integral p (LocalTheory.tuple D.placeSect _ c) := incl_mem_integral p _ l _ _ ε⁻¹ hε'
  have huu' : incl p (LocalTheory.tuple D.placeSect _ c) l (LocalTheory.sectPlace D.placeSect (c l))
      (LocalTheory.tuple_finite D.placeSect c l) ε *
      incl p (LocalTheory.tuple D.placeSect _ c) l (LocalTheory.sectPlace D.placeSect (c l))
        (LocalTheory.tuple_finite D.placeSect c l) ε⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hε0, map_one]
  refine ind2Term_eq_zero_of_scaleElt_eq_mul i p c ((((p : ℕ) : ℚ_[p])) ^ m) _ _ ?_ hu hu' huu' ?_
  · unfold InitialThetaData.scaleElt InitialThetaData.scaleEltAt
    exact hdec
  · rw [hshell]
    exact (smul_integral_eq_of_inv hu hu' huu').le

/-- **Exact criterion**: the (Ind2)-term for `G ⊆ latticeAut` (with `id ∈ G`) vanishes iff every
image `φ(q^{j²}·⊗𝓘)`, `φ ∈ G`, lies in `q^{j²}·hull(⊗𝓘)`. -/
theorem ind2TermWith_eq_zero_iff (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    {G : Set (LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
      LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c))}
    (hG : G ⊆ latticeAut p _) (hid : id ∈ G) :
    ind2TermWith D i p c G = 0 ↔ ∀ φ ∈ G, φ '' (D.scaleElt (nC D) i p c •
        LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) ⊆
      D.scaleElt (nC D) i p c • LocalTheory.leastHull (.finite p)
        (LocalTheory.tuple D.placeSect _ c)
        (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  unfold ind2TermWith
  rw [sub_eq_zero]
  exact componentVol_leastHull_thetaWith_eq_iff hG hid (D.isUnit_scaleElt _ i p c)
    (LocalTheory.tuple_isOver D.placeSect p c)

/-- **`ind2Term = 0` iff no tensor product of lattice automorphisms of the factors moves
`q^{j²}·⊗𝓘` outside `q^{j²}·hull(⊗𝓘)`.** -/
theorem ind2Term_eq_zero_iff (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c = 0 ↔ ∀ φ ∈ tensorAut p (LocalTheory.tuple D.placeSect _ c),
      φ '' (D.scaleElt (nC D) i p c •
        LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) ⊆
      D.scaleElt (nC D) i p c • LocalTheory.leastHull (.finite p)
        (LocalTheory.tuple D.placeSect _ c)
        (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  rw [ind2Term_eq_ind2TermWith]
  exact ind2TermWith_eq_zero_iff i p c (tensorAut_subset_latticeAut p _) (id_mem_tensorAut p _)

/-- **`Δ(D) = 0` iff no indeterminacy automorphism `⊗_j g_j` moves `q^{j²}·⊗𝓘` outside
`q^{j²}·hull(⊗𝓘)`** (at any capsule, prime and tuple). -/
theorem gap_eq_zero_iff_images :
    gap D = 0 ↔ ∀ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
      ∀ φ ∈ tensorAut p (LocalTheory.tuple D.placeSect _ c),
        φ '' (D.scaleElt (nC D) i p c •
          LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) ⊆
        D.scaleElt (nC D) i p c • LocalTheory.leastHull (.finite p)
          (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  rw [gap_eq_zero_iff_ind2Term]
  exact ⟨fun h i p c => (ind2Term_eq_zero_iff i p c).mp (h i p c),
    fun h i p c => (ind2Term_eq_zero_iff i p c).mpr (h i p c)⟩

/-- **The gap `Δ(D)` arises purely from the enlargement of `fieldUnitAut` to `tensorAut`**: if
`Δ(D) ≠ 0`, some capsule, prime and tuple carry an indeterminacy automorphism `φ ∈ tensorAut`
that is *not* a `ℤ_p^×`-scalar times a tensor product of field automorphisms, and which moves
`q^{j²}·⊗𝓘` outside `q^{j²}·hull(⊗𝓘)`. -/
theorem exists_tensorAut_not_fieldUnitAut_of_gap_ne_zero (h : gap D ≠ 0) :
    ∃ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
      (φ : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
        LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)),
      φ ∈ tensorAut p (LocalTheory.tuple D.placeSect _ c) ∧
        φ ∉ fieldUnitAut p (LocalTheory.tuple D.placeSect _ c) ∧
        ¬ φ '' (D.scaleElt (nC D) i p c •
          LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) ⊆
        D.scaleElt (nC D) i p c • LocalTheory.leastHull (.finite p)
          (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  by_contra hcon
  push Not at hcon
  refine h (gap_eq_zero_iff_images.mpr fun i p c φ hφ => ?_)
  by_cases hmem : φ ∈ fieldUnitAut p (LocalTheory.tuple D.placeSect _ c)
  · exact fieldUnitAut_image_subset (fieldStable_scaleElt i p c) φ hmem
  · exact hcon i p c φ hφ hmem

end

end GeneralizedData

/-! ### The gap for an arbitrary family of indeterminacy sets -/

/-- **A family of indeterminacy sets**, one for each prime and each packet. -/
def IndFamily (K : Type) [Field K] [NumberField K] : Type 1 :=
  ∀ (p : Nat.Primes) {ι : Type} [Fintype ι] (c : ι → Place K),
    Set (Tensor K (.finite p) c → Tensor K (.finite p) c)

/-- The family `tensorAut` (the indeterminacy of `ind2Term`, `gap`). -/
def tensorAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => tensorAut p c

/-- The family `fieldAut` of factorwise `ℚ_p`-algebra automorphisms. -/
def fieldAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => fieldAut p c

/-- The family `unitScalarAut` of `ℤ_p^×`-scalars. -/
def unitScalarAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => unitScalarAut p c

/-- The family `fieldUnitAut` of `ℤ_p^×`-scalars composed with field automorphisms. -/
def fieldUnitAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => fieldUnitAut p c

/-- The family `latticeAut` of all lattice automorphisms. -/
def latticeAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => latticeAut p c

section InitialGap

open Wall

variable (D : InitialThetaData.{0})

noncomputable section

/-- The local term of the gap for the indeterminacy family `F`: `∑_c w_c·ind2TermWith` at a
prime, `0` at `∞` (compare `gapHullAt`). -/
def gapHullAtWith (F : IndFamily D.Kt) (i : Fin (nC D)) : RationalPlace → ℝ
  | .finite p => ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p),
      LocalTheory.tupleWeight (.finite p) c *
        ind2TermWith D i p c (F p (LocalTheory.tuple D.placeSect _ c))
  | .infinite => 0

/-- **The gap computed from the (Ind2)-terms of the indeterminacy family `F`**:
`(1/ℓ*)·∑_i ∑ᶠ_{v_ℚ} ∑_c w_c·ind2TermWith`, the local formula `gap_eq` with `F` in place of
`tensorAut`. For `F = tensorAut` it is `gap D` (`gapWith_tensorAutFamily`). -/
def gapWith (F : IndFamily D.Kt) : ℝ :=
  (∑ i : Fin (nC D), ∑ᶠ vQ, gapHullAtWith D F i vQ) / nC D

/-- **`gapWith` for `tensorAut` is the gap `Δ(D)`** between (Var) and (SS). -/
theorem gapWith_tensorAutFamily : gapWith D (tensorAutFamily D.Kt) = gap D := by
  rw [gap_eq]
  unfold gapWith
  congr 1
  refine Finset.sum_congr rfl fun i _ => finsum_congr fun vQ => ?_
  rcases vQ with p | _
  · exact Finset.sum_congr rfl fun c _ => by
      rw [ind2Term_eq_ind2TermWith]
      rfl
  · rfl

/-- If every (Ind2)-term of the family `F` vanishes, `gapWith D F = 0`. -/
theorem gapWith_eq_zero_of_forall (F : IndFamily D.Kt)
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
        ind2TermWith D i p c (F p (LocalTheory.tuple D.placeSect _ c)) = 0) :
    gapWith D F = 0 := by
  unfold gapWith
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun i _ => ?_))
  refine finsum_eq_zero_of_forall_eq_zero fun vQ => ?_
  rcases vQ with p | _
  · exact Finset.sum_eq_zero fun c _ => by rw [h i p c, mul_zero]
  · rfl

/-- **The field gap** `gapField D`: the gap with the indeterminacy `tensorAut` replaced by the
factorwise field automorphisms `fieldAut`. -/
def gapField : ℝ := gapWith D (fieldAutFamily D.Kt)

/-- **`gapField D = 0` for every genuine initial Θ-datum**, unconditionally: at every finite prime
(tame or wild, `p = 2` or odd, ramified or unramified, bad or good) the (Ind2)-term for the field
automorphisms vanishes. -/
theorem gapField_eq_zero : gapField D = 0 :=
  gapWith_eq_zero_of_forall D _ fun i p c => ind2TermWith_fieldAut_eq_zero i p c

/-- **The unit-scalar gap** `gapWith D unitScalarAutFamily = 0`. -/
theorem gapUnitScalar_eq_zero : gapWith D (unitScalarAutFamily D.Kt) = 0 :=
  gapWith_eq_zero_of_forall D _ fun i p c => ind2TermWith_unitScalarAut_eq_zero i p c

/-- **The mixed gap** `gapWith D fieldUnitAutFamily = 0`. -/
theorem gapFieldUnit_eq_zero : gapWith D (fieldUnitAutFamily D.Kt) = 0 :=
  gapWith_eq_zero_of_forall D _ fun i p c => ind2TermWith_fieldUnitAut_eq_zero i p c

end

end InitialGap


end Ind2Tiers

end WallEquiv

end Iut
