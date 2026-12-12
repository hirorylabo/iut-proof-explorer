/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.Gap
import Iut.WallEquiv.VcI

/-!
# The exact (Ind2) orbit hull, its closed form, positivity and bounds

Let `p` be a prime and `c = (c_j)` a tuple of places over `p`. The (Ind2)-indeterminacy at `p`
is the class `LocalConstruct.tensorAut p c` of the tensor products `⊗_j g_j`, `g_j` **every**
`ℚ_p`-linear automorphism of the factor `K_{c j}` preserving the factor log-shell
`𝓘_{c j} = factorLogShell`, i.e. every `ℤ_p`-lattice automorphism of `𝓘_{c j}`
(`LocalConstruct.factorAut`). The theta-pilot component at `p` is the union of the images of
`q_{v_j}^{j²}·⊗_l 𝓘_{c l}` under `tensorAut` (`thetaComponent_eq_orbitUnion`), and
`Wall.ind2Term` (`Gap.lean`) is `μ^log(hull(Θ_{i,p,c})) − μ^log(q^{j²}·hull(⊗𝓘))`. This file
computes it **exactly**.

## Part A — lattice algebra (`Iut.LocalConstruct`)

* `exists_lattice_bases`, `exists_dual_of_not_mem_smul`, `mem_span_orbit_of_not_mem_smul`,
  `finrank_lattice_eq`: for a finitely generated `ℤ_p`-submodule `Λ` of a `ℚ_p`-space `V` with
  `V = ⋃ₙ p⁻ⁿ·Λ`, a `ℤ_p`-basis of `Λ` is a `ℚ_p`-basis of `V`, a primitive vector `u ∈ Λ \ pΛ`
  is a coordinate, and every `z ∈ Λ` is a `ℤ_p`-combination of the images `g u` under the
  `ℚ_p`-automorphisms `g` of `V` with `g(Λ) = Λ` (transvections `x ↦ x + f(x)·e`).
* **The log-shell is a lattice**: `isOpen_logShell_completion`, `isClosed_logShell_completion`,
  `isCompact_logShell_completion` (the log-shell of the completion `K_w` is a compact open
  subgroup, `padicLog` being a homomorphism on the principal units and `𝓞_w ⊆ 𝓘_w`);
  `padicEmb_mul_mem_logShell` (stable under `ℤ_p`); on the factor, the `ℤ_p`-submodule
  `factorLogShellSubmodule` (with the `ℤ_p`-module structure `instModulePadicIntFactor` by
  restriction of scalars), `factorLogShellSubmodule_fg` (finitely generated),
  `exists_smul_mem_factorLogShell` (`Factor = ⋃ₙ p⁻ⁿ·𝓘`), `finrank_factorLogShellSubmodule`
  (a free `ℤ_p`-lattice of rank `[K_v : ℚ_p]`), instances `Module.Finite`, `Module.Free`.
* **The scaling exponent** `logShellExp w y = κ(y) := max{k ∈ ℤ | y·𝓘_w ⊆ p^k·𝓘_w}` for
  `y ∈ K_w`: `logShellExp_mem`, `le_logShellExp`, `succ_logShellExp_not_mem` (maximality),
  and the sandwich `ord_p y − (a + b) − 1 < κ(y) ≤ ord_p y + (a + b)` (`logShellExp_gt`,
  `logShellExp_le`; `a, b` Mochizuki's exponents of IUT IV, Proposition 1.2(i)), the tame formula
  `logShellExp_eq_floor_of_tame` (`p` odd, `e ≤ p − 2`: `κ(y) = ⌊ord_p y⌋`) and the
  exact equality criterion `ordp_eq_logShellExp_iff` (`ord_p y = κ(y) ↔ y·𝓘_w = p^κ·𝓘_w`).
  `mem_logShellScaleSet_iff`, `smul_factorLogShell_eq_iff` transport this to `Factor K p v`.

## Part B — the exact orbit hull (`Iut.LocalConstruct`)

* `smul_mem_span_factorAut_orbit`: **the key orbit lemma on a factor**: maximality of `κ`
  yields `λ₀ ∈ 𝓘` with `y·λ₀ = p^κ·u₀`, `u₀ ∈ 𝓘 \ p𝓘`, so `p^κ·𝓘 ⊆ span_{ℤ_p} {g(y·λ)}`.
* `incl_smul_tensorLogShell_subset_logShellExp`, `orbitUnion_subset_smul_tensorLogShell`,
  `smul_tensorLogShell_subset_span_orbitUnion`: for `x = incl_l(y)`,
  `⋃_φ φ(x·⊗𝓘) ⊆ p^κ·⊗𝓘 ⊆ span_{ℤ_p}(⋃_φ φ(x·⊗𝓘))`.
* **`leastHull_orbitUnion_incl` (Exact Orbit Hull Theorem)**:
  `hull(⋃_{φ ∈ tensorAut} φ(incl_l(y)·⊗𝓘)) = p^{κ(y)}·hull(⊗𝓘)` for every prime `p`
  (tame or wild, odd or `2`; no tameness is used, only that `𝓘` is a lattice) and `y ≠ 0`.
  The regions `b·(R_I)^∼` are `ℤ_p`-submodules, so a hull containing the union contains its span.
* `componentVol_smul_padic_zpow`, `componentVol_incl_smul_integral`: the volumes
  `μ^log(p^n·X) = −n·log p + μ^log(X)` and `μ^log(incl_l(y)·(R_I)^∼) = −ord_p(y)·log p`.

## Part C — the genuine initial Θ-data (`Iut.WallEquiv`)

* **`ind2Term_eq`: `ind2Term D i p c = (ord_p(q_v^{j²}) − κ)·log p`**, `κ = ind2Exp D i p c`.
* `ind2Exp_le_ordp`, `ind2Term_eq_zero_iff` (`ind2Term = 0 ↔ ord_p(q^{j²}) = κ`, hence
  `ord_p(q^{j²}) ∈ ℤ`), `ind2Term_eq_zero_iff_smul_logShell_eq` (`↔ q^{j²}·𝓘 = p^κ·𝓘`).
* Bounds independent of the sizes `ord_w(q_w)`: `ind2Term_lt` (`< (a + b + 1)·log p`),
  `ind2Term_lt_log_add` (`< log p + [p − 2 < e]·(3 + log e)`), `ind2Term_le_bound`
  (`≤ log p + 3 + log [K : ℚ]`), `gap_le_sum_log_add`
  (`Δ(D) ≤ ∑_{p ∈ badChars} (log p + 3 + log [K : ℚ])`), and in the tame case
  `ind2Term_lt_log_of_tame` (`< log p`), `gap_le_sum_log_of_tame` (`Δ(D) ≤ ∑ log p`).
* Tame odd prime (`Odd p`, `e ≤ p − 2` at the place of the distinguished label):
  `ind2Exp_eq_floor_of_tame`, `ind2Term_eq_fract_of_tame`: `ind2Term = {ord_p(q^{j²})}·log p`.
* **Vanishing**: `ind2Term_eq_zero_of_unramified` (`p` odd, `e = 1` at the place of the
  distinguished label, even if `p` is a bad residue characteristic and `q^{j²} ∉ ℚ_p`);
  `ind2Term_eq_zero_of_qroot_eq_one` (`q_v = 1`, any prime including `2`). At `p = 2` the
  unramified vanishing is *not* a theorem of the local log-shell (`ind2Term_two_unramified`
  gives `ind2Term ∈ {0, log 2, 2 log 2}`; the computation `log(1 + 2𝓞) ≡ 2(x − x²) mod 4𝓞`
  shows `𝓘_w` is not an `𝓞_w`-module for unramified `K_w ≠ ℚ_2`); for genuine Θ-data this is
  vacuous, because at the bad places `ℓ ∣ e_v` (`ell_dvd_ramIdx_of_bad`), and elsewhere `q_v = 1`.
* **Non-vanishing at the bad places**: `not_exists_int_ordp_qroot_pow` (from
  `InitialThetaData.ordp_qroot` and `coprime_qOrder`: `ord_p(q_v^m) ∉ ℤ` for `ℓ ∤ m`),
  `not_exists_int_ordp_ind2Elt` (`m = j²`, `1 ≤ j ≤ ℓ* < ℓ`), `ell_dvd_ramIdx_of_bad`,
  `ramIdx_ne_one_of_bad`. Since `κ ∈ ℤ`: **`ind2Term_pos_of_isBadK`** (`ind2Term > 0` at every
  prime, tame or wild), the quantitative `fract_mul_log_le_ind2Term` and
  `ind2Term_ge_of_isBadK` (`≥ log p/(2ℓ[F : ℚ])`), and **`gap_pos_of_mem_VBad`: `Δ(D) > 0` for
  every initial Θ-datum with `V_mod^bad ≠ ∅`**, `gap_pos_of_isBadK`.

## Honesty note

The positivity `Δ(D) > 0` is a theorem about the project's *deliberate enlargement* of (Ind2)
(IUT III, Theorem 3.11): every `ℤ_p`-lattice automorphism of every factor log-shell, one for
each tensor factor (`IndAut.lean`). For this class the orbit of `q^{j²}·𝓘` fills `p^κ·𝓘`, with
`κ ∈ ℤ`, so the hull cannot see the fractional part of `ord_p(q^{j²})`. It says nothing about the
smaller class generated by `Ism` of IUT III, Proposition 1.2(vi), nor about the truth of the
Scholze–Stix inequality or of IUT.
-/

namespace Iut

open scoped Pointwise

namespace LocalConstruct

section Abstract

universe v

variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V]

lemma padicInt_smul_eq (r : ℤ_[p]) (x : V) : r • x = (r : ℚ_[p]) • x := by
  rw [← algebraMap_smul ℚ_[p] r x]; rfl

/-- **A `ℤ_p`-basis of a full lattice is a `ℚ_p`-basis**: a finitely generated `ℤ_p`-submodule
`Λ` of a `ℚ_p`-vector space `V` with `V = ⋃ₙ p⁻ⁿ·Λ` is free, and a `ℤ_p`-basis of `Λ` is a
`ℚ_p`-basis of `V`. -/
theorem exists_lattice_bases (Λ : Submodule ℤ_[p] V) [Module.Finite ℤ_[p] Λ]
    (hspan : ∀ x : V, ∃ n : ℕ, ((p : ℚ_[p]) ^ n) • x ∈ Λ) :
    ∃ (ι : Type v) (_ : Fintype ι) (b : Module.Basis ι ℤ_[p] Λ) (B : Module.Basis ι ℚ_[p] V),
      ∀ i, B i = ((b i : Λ) : V) := by
  classical
  haveI : Module.IsTorsionFree ℤ_[p] V := Module.IsTorsionFree.trans ℚ_[p]
  haveI : Module.Free ℤ_[p] Λ := inferInstance
  let b := Module.Free.chooseBasis ℤ_[p] Λ
  have hli : LinearIndependent ℤ_[p] (fun i => ((b i : Λ) : V)) :=
    b.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hliQ : LinearIndependent ℚ_[p] (fun i => ((b i : Λ) : V)) :=
    (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).mp hli
  have hsp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range fun i => ((b i : Λ) : V)) := by
    intro x _
    obtain ⟨n, hn⟩ := hspan x
    have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h1 : (((p : ℚ_[p]) ^ n) • x) ∈
        Submodule.span ℚ_[p] (Set.range fun i => ((b i : Λ) : V)) := by
      have hb : (⟨_, hn⟩ : Λ) ∈ Submodule.span ℤ_[p] (Set.range b) := by
        rw [b.span_eq]; trivial
      have := Submodule.apply_mem_span_image_of_mem_span (Λ.subtype) hb
      rw [← Set.range_comp] at this
      exact (Submodule.span_le_restrictScalars ℤ_[p] ℚ_[p] _) this
    have := Submodule.smul_mem _ ((p : ℚ_[p]) ^ n)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hpn, one_smul] at this
  exact ⟨_, inferInstance, b, Module.Basis.mk hliQ hsp, fun i => by simp⟩

/-- **A primitive vector of a lattice is a coordinate**: if `Λ` is a finitely generated
`ℤ_p`-submodule of a `ℚ_p`-vector space `V` with `V = ⋃ₙ p⁻ⁿ·Λ`, and `u ∈ Λ` is not in `p·Λ`,
there is a `ℚ_p`-linear form `f` on `V`, integral on `Λ`, with `f u = 1`. -/
theorem exists_dual_of_not_mem_smul (Λ : Submodule ℤ_[p] V) [Module.Finite ℤ_[p] Λ]
    (hspan : ∀ x : V, ∃ n : ℕ, ((p : ℚ_[p]) ^ n) • x ∈ Λ)
    {u : V} (hu : u ∈ Λ) (hnot : ¬ ∃ x ∈ Λ, u = (p : ℚ_[p]) • x) :
    ∃ f : V →ₗ[ℚ_[p]] ℚ_[p], f u = 1 ∧ ∀ x ∈ Λ, ∃ r : ℤ_[p], f x = (r : ℚ_[p]) := by
  classical
  obtain ⟨ι, _, b, B, hB⟩ := exists_lattice_bases Λ hspan
  have hcoord : ∀ (x : Λ) (j : ι), B.repr (x : V) j = ((b.repr x j : ℤ_[p]) : ℚ_[p]) := by
    intro x j
    have hx : (x : V) = ∑ i, ((b.repr x i : ℤ_[p]) : ℚ_[p]) • B i := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [Submodule.coe_sum, Submodule.coe_smul, padicInt_smul_eq, hB]
    rw [hx, B.repr_sum_self]
  have hex : ∃ i, ¬ (p : ℤ_[p]) ∣ b.repr ⟨u, hu⟩ i := by
    by_contra hcon
    push Not at hcon
    choose c hc using hcon
    refine hnot ⟨((∑ i, c i • (b i : Λ) : Λ) : V), (∑ i, c i • (b i : Λ) : Λ).2, ?_⟩
    have h1 : (⟨u, hu⟩ : Λ) = (p : ℤ_[p]) • ∑ i, c i • (b i : Λ) := by
      conv_lhs => rw [← b.sum_repr ⟨u, hu⟩]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← hc i]
    have h2 := congrArg (fun z : Λ => (z : V)) h1
    simp only [Submodule.coe_smul, padicInt_smul_eq] at h2
    rw [h2]
    simp
  obtain ⟨i, hi⟩ := hex
  have hunit : IsUnit (b.repr ⟨u, hu⟩ i) := by
    rw [PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => hi
      ((PadicInt.norm_lt_one_iff_dvd _).mp h))
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  refine ⟨(w : ℚ_[p]) • B.coord i, ?_, ?_⟩
  · have := hcoord ⟨u, hu⟩ i
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    rw [this, ← PadicInt.coe_mul, hw, PadicInt.coe_one]
  · intro x hx
    refine ⟨w * b.repr ⟨x, hx⟩ i, ?_⟩
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    rw [hcoord ⟨x, hx⟩ i, PadicInt.coe_mul]

/-- **A full lattice has `ℤ_p`-rank `dim_{ℚ_p} V`.** -/
theorem finrank_lattice_eq (Λ : Submodule ℤ_[p] V) [Module.Finite ℤ_[p] Λ]
    (hspan : ∀ x : V, ∃ n : ℕ, ((p : ℚ_[p]) ^ n) • x ∈ Λ) :
    Module.finrank ℤ_[p] Λ = Module.finrank ℚ_[p] V := by
  obtain ⟨ι, _, b, B, -⟩ := exists_lattice_bases Λ hspan
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis B]

/-- **Transitivity on primitive vectors, in the span form**: if `u ∈ Λ \ p·Λ`, every element of
`Λ` is a `ℤ_p`-combination of the images `g u` of `u` under the `ℚ_p`-linear automorphisms `g`
of `V` with `g(Λ) = Λ` (a transvection moves `u` to `u + e` for every `e ∈ Λ ∩ ker f`). -/
theorem mem_span_orbit_of_not_mem_smul (Λ : Submodule ℤ_[p] V) [Module.Finite ℤ_[p] Λ]
    (hspan : ∀ x : V, ∃ n : ℕ, ((p : ℚ_[p]) ^ n) • x ∈ Λ)
    {u : V} (hu : u ∈ Λ) (hnot : ¬ ∃ x ∈ Λ, u = (p : ℚ_[p]) • x) {z : V} (hz : z ∈ Λ) :
    z ∈ Submodule.span ℤ_[p]
      {x : V | ∃ g : V ≃ₗ[ℚ_[p]] V, g '' (Λ : Set V) = Λ ∧ x = g u} := by
  obtain ⟨f, hfu, hf⟩ := exists_dual_of_not_mem_smul Λ hspan hu hnot
  obtain ⟨r, hr⟩ := hf z hz
  set e : V := z - r • u with he_def
  have heΛ : e ∈ Λ := Λ.sub_mem hz (Λ.smul_mem r hu)
  have hfe : f e = 0 := by
    rw [he_def, map_sub, padicInt_smul_eq, map_smul, hfu, hr, smul_eq_mul, mul_one, sub_self]
  have hmulΛ : ∀ x ∈ Λ, ∀ w ∈ Λ, f x • w ∈ Λ := by
    intro x hx w hw
    obtain ⟨s, hs⟩ := hf x hx
    rw [hs, ← padicInt_smul_eq]
    exact Λ.smul_mem s hw
  have key : ∀ (e' : V) (he' : e' ∈ Λ) (h0 : f e' = 0),
      (LinearEquiv.transvection h0) '' (Λ : Set V) = Λ := by
    intro e' he' h0
    have h1 : ∀ y ∈ Λ, LinearEquiv.transvection h0 y ∈ Λ := fun y hy => by
      rw [LinearEquiv.transvection.apply]
      exact Λ.add_mem hy (hmulΛ y hy e' he')
    have h2 : ∀ y ∈ Λ, (LinearEquiv.transvection h0).symm y ∈ Λ := fun y hy => by
      change LinearMap.transvection f (-e') y ∈ Λ
      rw [LinearMap.transvection.apply]
      exact Λ.add_mem hy (hmulΛ y hy _ (Λ.neg_mem he'))
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h1 x hx
    · intro hy
      exact ⟨_, h2 y hy, by simp⟩
  have hu_mem : u ∈ Submodule.span ℤ_[p]
      {x : V | ∃ g : V ≃ₗ[ℚ_[p]] V, g '' (Λ : Set V) = Λ ∧ x = g u} :=
    Submodule.subset_span ⟨LinearEquiv.refl ℚ_[p] V, by simp, rfl⟩
  have hTu : LinearEquiv.transvection hfe u ∈ Submodule.span ℤ_[p]
      {x : V | ∃ g : V ≃ₗ[ℚ_[p]] V, g '' (Λ : Set V) = Λ ∧ x = g u} :=
    Submodule.subset_span ⟨_, key e heΛ hfe, rfl⟩
  have hTu' : LinearEquiv.transvection hfe u = u + e := by
    rw [LinearEquiv.transvection.apply, hfu, one_smul]
  have hz' : z = r • u + (LinearEquiv.transvection hfe u - u) := by
    rw [hTu']
    simp [he_def]
  rw [hz']
  exact Submodule.add_mem _ (Submodule.smul_mem _ r hu_mem) (Submodule.sub_mem _ hTu hu_mem)

omit [Module ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] in
/-- A `ℤ_p`-submodule of a finitely generated one is finitely generated. -/
lemma fg_of_le_of_fg {Λ M : Submodule ℤ_[p] V}
    (hle : Λ ≤ M) (hM : M.FG) : Λ.FG := by
  haveI : IsNoetherian ℤ_[p] M := isNoetherian_of_fg_of_noetherian M hM
  have h := (IsNoetherian.noetherian (Λ.comap M.subtype)).map M.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hle] at h

end Abstract

/-! ### The log-shell of a completion is a compact open `ℤ_p`-lattice -/

section Completion

open PadicLogVolume NumberField

universe u

variable {K : Type u} [Field K] [NumberField K] (w : FinitePlace K)

/-- `p` as an element of the completion `K_w` (local notation). -/
local notation "pw" => ((residueChar w : ℕ) : completionAt K w)

lemma logShell_add_mem {x y : completionAt K w}
    (hx : x ∈ Iut.logShell (completionAt K w) (residueChar w))
    (hy : y ∈ Iut.logShell (completionAt K w) (residueChar w)) :
    x + y ∈ Iut.logShell (completionAt K w) (residueChar w) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u * v, norm_mul_sub_one_lt hu hv, ?_⟩
  rw [padicLog_mul (residueChar_prime w) (norm_residueChar_lt_one w) hu hv, mul_add]

lemma logShell_neg_mem {x : completionAt K w}
    (hx : x ∈ Iut.logShell (completionAt K w) (residueChar w)) :
    -x ∈ Iut.logShell (completionAt K w) (residueChar w) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨u⁻¹, norm_inv_sub_one_lt hu, ?_⟩
  rw [padicLog_inv (residueChar_prime w) (norm_residueChar_lt_one w) hu, mul_neg]

/-- The log-shell of a completion as an additive subgroup. -/
def logShellAddSubgroup' : AddSubgroup (completionAt K w) where
  carrier := Iut.logShell (completionAt K w) (residueChar w)
  zero_mem' := zero_mem_logShell
  add_mem' := logShell_add_mem w
  neg_mem' := logShell_neg_mem w

lemma coe_logShellAddSubgroup' :
    (logShellAddSubgroup' w : Set (completionAt K w)) =
      Iut.logShell (completionAt K w) (residueChar w) := rfl

/-- **The log-shell of a completion is open** (an additive subgroup containing the unit ball). -/
theorem isOpen_logShell_completion :
    IsOpen (Iut.logShell (completionAt K w) (residueChar w)) := by
  rw [← coe_logShellAddSubgroup']
  exact AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    (Metric.closedBall_mem_nhds (0 : completionAt K w) one_pos)
    (closedBall_subset_logShell (residueChar_prime w) (norm_residueChar_lt_one w)))

/-- **The log-shell of a completion is closed.** -/
theorem isClosed_logShell_completion :
    IsClosed (Iut.logShell (completionAt K w) (residueChar w)) := by
  rw [← coe_logShellAddSubgroup']
  exact AddSubgroup.isClosed_of_isOpen _ (isOpen_logShell_completion w)

/-- **The log-shell of a completion is compact.** -/
theorem isCompact_logShell_completion :
    IsCompact (Iut.logShell (completionAt K w) (residueChar w)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_logShell_completion w)
    (logShell_isBounded (residueChar_prime w) (norm_residueChar_lt_one w))

variable {w} {p : ℕ} [Fact p.Prime] (hw : residueChar w = p)

/-- **The log-shell of a completion is a `ℤ_p`-module**: `a·x ∈ 𝓘_w` for `a ∈ ℤ_p`, `x ∈ 𝓘_w`
(a closed subgroup, `ℕ` dense in `ℤ_p`). -/
theorem padicEmb_mul_mem_logShell (a : ℤ_[p]) {x : completionAt K w}
    (hx : x ∈ Iut.logShell (completionAt K w) p) :
    padicEmb hw (a : ℚ_[p]) * x ∈ Iut.logShell (completionAt K w) p := by
  subst hw
  have hcl := isClosed_logShell_completion w
  refine (PadicInt.denseRange_natCast (p := residueChar w)).induction_on a
    (hcl.preimage ?_) fun n => ?_
  · exact ((continuous_padicEmb (w := w) rfl).comp continuous_subtype_val).mul continuous_const
  · have : padicEmb (w := w) rfl ((n : ℤ_[residueChar w]) : ℚ_[residueChar w]) * x = n • x := by
      simp
    change padicEmb (w := w) rfl ((n : ℤ_[residueChar w]) : ℚ_[residueChar w]) * x ∈ _
    rw [this]
    exact (logShellAddSubgroup' w).nsmul_mem hx n

end Completion

/-! ### The log-shell of a factor is a full `ℤ_p`-lattice -/

section FactorLattice

open NumberField

universe u

variable {K : Type u} [Field K] [NumberField K] (p : Nat.Primes) (v : Place K)

/-- **The `ℤ_p`-module structure of a factor** (restriction of scalars along `ℤ_p → ℚ_p`). -/
noncomputable instance instModulePadicIntFactor : Module ℤ_[p] (Factor K p v) :=
  Module.compHom _ (algebraMap ℤ_[p] ℚ_[p])

instance instIsScalarTowerPadicIntFactor : IsScalarTower ℤ_[p] ℚ_[p] (Factor K p v) :=
  ⟨fun r s x => by
    change ((r : ℚ_[p]) * s) • x = (r : ℚ_[p]) • s • x
    exact mul_smul _ _ _⟩

variable {p v}

lemma padicInt_smul_factor (r : ℤ_[p]) (x : Factor K p v) : r • x = (r : ℚ_[p]) • x := rfl

/-- The scalar action of `ℚ_p` on the factor, in terms of the completion. -/
lemma smul_factorMk (h : IsOver K p v) (t : ℚ_[p]) (z : completionAt K (finPart K v)) :
    t • factorMk p v z = factorMk p v (padicEmb h.residueChar_finPart t * z) := by
  rw [Algebra.smul_def, algebraMap_factor_apply_of_isOver p v h, ← map_mul]

variable (p v)

/-- **The log-shell of a factor as a `ℤ_p`-submodule**: the image of the log-shell of the
completion (an additive subgroup stable under `ℤ_p`, `padicEmb_mul_mem_logShell`) in the
factor. -/
noncomputable def factorLogShellSubmodule : Submodule ℤ_[p] (Factor K p v) where
  carrier := factorLogShell p v
  zero_mem' := ⟨0, zero_mem_logShell, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    by_cases h : IsOver K p v
    · have hres := h.residueChar_finPart
      rw [← hres] at hx hy
      exact ⟨x + y, by rw [← hres]; exact logShell_add_mem _ hx hy, map_add _ _ _⟩
    · haveI := subsingleton_factor p v h
      exact ⟨0, zero_mem_logShell, Subsingleton.elim _ _⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    by_cases h : IsOver K p v
    · refine ⟨padicEmb h.residueChar_finPart (r : ℚ_[p]) * x,
        padicEmb_mul_mem_logShell h.residueChar_finPart r hx, ?_⟩
      exact (smul_factorMk h (r : ℚ_[p]) x).symm
    · haveI := subsingleton_factor p v h
      exact ⟨0, zero_mem_logShell, Subsingleton.elim _ _⟩

lemma coe_factorLogShellSubmodule :
    (factorLogShellSubmodule p v : Set (Factor K p v)) = factorLogShell p v := rfl

lemma mem_factorLogShellSubmodule {x : Factor K p v} :
    x ∈ factorLogShellSubmodule p v ↔ x ∈ factorLogShell p v := Iff.rfl

/-- **The log-shell of a factor is a finitely generated `ℤ_p`-module** (its coordinates are
bounded). -/
theorem factorLogShellSubmodule_fg : (factorLogShellSubmodule p v).FG := by
  obtain ⟨C, hC0, hC⟩ := exists_factorLogShell_coord_bound p v
  set bs := Module.finBasis ℚ_[p] (Factor K p v)
  have hp1 : ‖((p : ℕ) : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
  have hp0 : ((p : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C + 1) by positivity) hp1
  have hNC : ‖((p : ℕ) : ℚ_[p])‖ ^ N * C ≤ 1 :=
    calc ‖((p : ℕ) : ℚ_[p])‖ ^ N * C ≤ 1 / (C + 1) * C :=
          mul_le_mul_of_nonneg_right hN.le hC0
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          linarith
  set q : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ N with hq
  let M0 : Submodule ℤ_[p] (Factor K p v) :=
    Submodule.span ℤ_[p] (Set.range fun k => q⁻¹ • bs k)
  have hfin : (Set.range fun k => q⁻¹ • bs k).Finite := Set.finite_range _
  have hM0 : M0.FG := Submodule.fg_span hfin
  have hle : factorLogShellSubmodule p v ≤ M0 := by
    intro x hx
    rw [← bs.sum_repr x]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : ‖bs.repr x k * q‖ ≤ 1 := by
      rw [norm_mul, mul_comm, hq, norm_pow]
      exact (mul_le_mul_of_nonneg_left (hC x hx k) (by positivity)).trans hNC
    let r : ℤ_[p] := ⟨_, hk⟩
    have : bs.repr x k • bs k = r • (q⁻¹ • bs k) := by
      rw [padicInt_smul_factor]
      change _ = (bs.repr x k * q) • _
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), mul_one]
    rw [this]
    exact M0.smul_mem r (Submodule.subset_span ⟨k, rfl⟩)
  exact fg_of_le_of_fg hle hM0

instance : Module.Finite ℤ_[p] (factorLogShellSubmodule p v) :=
  Module.Finite.iff_fg.mpr (factorLogShellSubmodule_fg p v)

/-- **The factor is the union of the scaled log-shells** `p⁻ⁿ·𝓘`. -/
theorem exists_smul_mem_factorLogShell (x : Factor K p v) :
    ∃ n : ℕ, ((p : ℕ) : ℚ_[p]) ^ n • x ∈ factorLogShellSubmodule p v := by
  by_cases h : IsOver K p v
  · obtain ⟨y, rfl⟩ := factorMk_surjective p v x
    have hp1 : ‖((p : ℕ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
    have hpk := norm_natCast_lt_one_completion (p := p) h.residueChar_finPart
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖y‖ + 1) by positivity) hpk
    refine ⟨n, ?_⟩
    rw [smul_factorMk h]
    refine factorMk_mem_factorLogShell_of_norm_le_one p v _ ?_
    rw [norm_mul, map_pow, map_natCast, norm_pow]
    calc ‖((p : ℕ) : completionAt K (finPart K v))‖ ^ n * ‖y‖ ≤ 1 / (‖y‖ + 1) * ‖y‖ :=
          mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          linarith
  · haveI := subsingleton_factor p v h
    exact ⟨0, by rw [Subsingleton.elim (((p : ℕ) : ℚ_[p]) ^ 0 • x) 0]; exact zero_mem _⟩

/-- **The log-shell of a factor is a free `ℤ_p`-lattice of full rank**: `Module.Finite`,
`Module.Free`, and its rank is `dim_{ℚ_p}` of the factor. -/
theorem finrank_factorLogShellSubmodule :
    Module.finrank ℤ_[p] (factorLogShellSubmodule p v) = Module.finrank ℚ_[p] (Factor K p v) :=
  finrank_lattice_eq _ (exists_smul_mem_factorLogShell p v)

instance : Module.Free ℤ_[p] (factorLogShellSubmodule p v) := by
  haveI : Module.IsTorsionFree ℤ_[p] (Factor K p v) := Module.IsTorsionFree.trans ℚ_[p]
  infer_instance

end FactorLattice

/-! ### The lattice scaling exponent `κ` -/

section Kappa

open NumberField PadicLogVolume

universe u

variable {K : Type u} [Field K] [NumberField K] (w : FinitePlace K)

/-- `p` as an element of the completion `K_w` (local notation). -/
local notation "pw" => ((residueChar w : ℕ) : completionAt K w)

/-- **The scaling exponents of `y`**: the integers `k` with `y·𝓘_w ⊆ p^k·𝓘_w`. -/
def logShellScaleSet (y : completionAt K w) : Set ℤ :=
  {k | ∀ z ∈ Iut.logShell (completionAt K w) (residueChar w),
    ∃ z' ∈ Iut.logShell (completionAt K w) (residueChar w), y * z = pw ^ k * z'}

/-- **The `ℤ_p`-lattice scaling exponent `κ(y)`** of `y ∈ K_w` relative to the log-shell
`𝓘_w`: the largest integer `k` with `y·𝓘_w ⊆ p^k·𝓘_w` (`logShellExp_mem`,
`le_logShellExp`; for `y ≠ 0` this set is nonempty and bounded above, `logShellExp_lt`,
`logShellExp_le`). -/
noncomputable def logShellExp (y : completionAt K w) : ℤ := sSup (logShellScaleSet w y)

variable {w}

/-- **`⌊ord_p y − (a + b)⌋` is a scaling exponent** (IUT IV, Proposition 1.2(i)). -/
lemma floor_mem_logShellScaleSet {y : completionAt K w} (hy : y ≠ 0) :
    ⌊ordp K w y - (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w))⌋ ∈ logShellScaleSet w y :=
  fun _ hz => exists_mul_mem_logShell w hy hz

/-- **Upper bound for the scaling exponents**: `k ≤ ord_p y + a + b`. -/
lemma le_ordp_add_of_mem_logShellScaleSet {y : completionAt K w} (hy : y ≠ 0) {k : ℤ}
    (hk : k ∈ logShellScaleSet w y) :
    (k : ℝ) ≤ ordp K w y + (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w)) := by
  have hρ : 0 < ‖pw‖ := norm_residueChar_pos w
  have hρ1 : ‖pw‖ < 1 := norm_residueChar_lt_one w
  have h2p : (2 * pw) ≠ 0 := mul_ne_zero two_ne_zero (residueChar_ne_zero' w)
  have hz0 : (2 * pw)⁻¹ * varpiA w ∈ Iut.logShell (completionAt K w) (residueChar w) := by
    simpa using mul_mem_logShell_of_norm_le_one w (r := 1) (by simp)
  obtain ⟨z', hz', hyz⟩ := hk _ hz0
  have hdiv := norm_div_le_one_of_mem_logShell w hz'
  have hBpos : 0 < ‖(2 * pw)⁻¹ * varpiB w‖ :=
    norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero h2p) (varpiB_ne_zero w))
  rw [norm_div, div_le_one hBpos, norm_mul] at hdiv
  have hinv : 0 < ‖(2 * pw)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero h2p)
  have hnorm := congrArg norm hyz
  rw [norm_mul, norm_mul, norm_mul, norm_zpow] at hnorm
  have hnorm' : ‖y‖ * ‖varpiA w‖ ≤ ‖pw‖ ^ k * ‖varpiB w‖ := by
    refine le_of_mul_le_mul_left ?_ hinv
    calc ‖(2 * pw)⁻¹‖ * (‖y‖ * ‖varpiA w‖) = ‖pw‖ ^ k * ‖z'‖ := by rw [← hnorm]; ring
      _ ≤ ‖pw‖ ^ k * (‖(2 * pw)⁻¹‖ * ‖varpiB w‖) :=
          mul_le_mul_of_nonneg_left hdiv (zpow_nonneg hρ.le _)
      _ = ‖(2 * pw)⁻¹‖ * (‖pw‖ ^ k * ‖varpiB w‖) := by ring
  rw [norm_eq_rpow_ordp w hy, norm_eq_rpow_of_ordp w (varpiA_ne_zero w) (ordp_varpiA w),
    norm_eq_rpow_of_ordp w (varpiB_ne_zero w) (ordp_varpiB w), ← Real.rpow_add hρ,
    ← Real.rpow_intCast, ← Real.rpow_add hρ,
    Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1] at hnorm'
  linarith

lemma bddAbove_logShellScaleSet {y : completionAt K w} (hy : y ≠ 0) :
    BddAbove (logShellScaleSet w y) :=
  ⟨⌊ordp K w y + (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w))⌋, fun _ hk =>
    Int.le_floor.mpr (le_ordp_add_of_mem_logShellScaleSet hy hk)⟩

lemma nonempty_logShellScaleSet {y : completionAt K w} (hy : y ≠ 0) :
    (logShellScaleSet w y).Nonempty :=
  ⟨_, floor_mem_logShellScaleSet hy⟩

/-- **`κ(y)` is a scaling exponent**: `y·𝓘_w ⊆ p^{κ(y)}·𝓘_w`. -/
theorem logShellExp_mem {y : completionAt K w} (hy : y ≠ 0) :
    logShellExp w y ∈ logShellScaleSet w y :=
  Int.csSup_mem (nonempty_logShellScaleSet hy) (bddAbove_logShellScaleSet hy)

/-- **`κ(y)` is the largest scaling exponent.** -/
theorem le_logShellExp {y : completionAt K w} (hy : y ≠ 0) {k : ℤ}
    (hk : k ∈ logShellScaleSet w y) : k ≤ logShellExp w y :=
  le_csSup (bddAbove_logShellScaleSet hy) hk

/-- **`κ(y) + 1` is not a scaling exponent** (maximality). -/
theorem succ_logShellExp_not_mem {y : completionAt K w} (hy : y ≠ 0) :
    logShellExp w y + 1 ∉ logShellScaleSet w y := fun h =>
  absurd (le_logShellExp hy h) (by omega)

/-- **Lower bound for `κ`**: `ord_p y − (a + b) − 1 < κ(y)`. -/
theorem logShellExp_gt {y : completionAt K w} (hy : y ≠ 0) :
    ordp K w y - (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w)) - 1 < logShellExp w y := by
  have h1 := le_logShellExp hy (floor_mem_logShellScaleSet hy)
  have h2 := Int.sub_one_lt_floor (ordp K w y - (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w)))
  have h3 : ((⌊ordp K w y - (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w))⌋ : ℤ) : ℝ) ≤ (logShellExp w y : ℝ) := by
    exact_mod_cast h1
  linarith

/-- **Upper bound for `κ`**: `κ(y) ≤ ord_p y + (a + b)`. -/
theorem logShellExp_le {y : completionAt K w} (hy : y ≠ 0) :
    (logShellExp w y : ℝ) ≤ ordp K w y + (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w)) :=
  le_ordp_add_of_mem_logShellScaleSet hy (logShellExp_mem hy)

/-- `1 ∈ 𝓘_w`. -/
lemma one_mem_logShell_completion :
    (1 : completionAt K w) ∈ Iut.logShell (completionAt K w) (residueChar w) :=
  closedBall_subset_logShell (residueChar_prime w) (norm_residueChar_lt_one w)
    (by simp)

/-- A scalar `z` with `z·𝓘 = 𝓘` has `‖z‖ ≥ 1` (powers of `z` would shrink the bounded set `𝓘`,
which contains `1`). -/
lemma one_le_norm_of_smul_eq {z : completionAt K w}
    (hz : z • Iut.logShell (completionAt K w) (residueChar w) =
      Iut.logShell (completionAt K w) (residueChar w)) : 1 ≤ ‖z‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (logShell_isBounded (residueChar_prime w) (norm_residueChar_lt_one w))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (one_mem_logShell_completion (w := w)))
  have hpow : ∀ n : ℕ, z ^ n • Iut.logShell (completionAt K w) (residueChar w) =
      Iut.logShell (completionAt K w) (residueChar w) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, hz]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hlt
  have hε : (0 : ℝ) < 1 / (M + 1) := by positivity
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have h1 := hpow n
  have hmem : (1 : completionAt K w) ∈ z ^ n • Iut.logShell (completionAt K w) (residueChar w) := by
    rw [h1]; exact one_mem_logShell_completion (w := w)
  obtain ⟨x, hx, hx1⟩ := hmem
  have hxn := hM x hx
  have : (1 : ℝ) ≤ ‖z‖ ^ n * M := by
    calc (1 : ℝ) = ‖(1 : completionAt K w)‖ := norm_one.symm
      _ = ‖z ^ n * x‖ := by rw [← hx1]; rfl
      _ = ‖z‖ ^ n * ‖x‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖z‖ ^ n * M := mul_le_mul_of_nonneg_left hxn (by positivity)
  have h2 : ‖z‖ ^ n * M ≤ 1 / (M + 1) * M :=
    mul_le_mul_of_nonneg_right hn.le hM0
  have h3 : 1 / (M + 1) * M < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  linarith

/-- **`‖z‖ = 1` if `z·𝓘 = 𝓘`.** -/
lemma norm_eq_one_of_smul_eq {z : completionAt K w}
    (hz : z • Iut.logShell (completionAt K w) (residueChar w) =
      Iut.logShell (completionAt K w) (residueChar w)) : ‖z‖ = 1 := by
  have h1 := one_le_norm_of_smul_eq hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : (1 : completionAt K w) ∈ (0 : completionAt K w) •
        Iut.logShell (completionAt K w) (residueChar w) := by
      rw [hz]; exact one_mem_logShell_completion (w := w)
    obtain ⟨x, -, hx⟩ := this
    simp at hx
  have hz' : z⁻¹ • Iut.logShell (completionAt K w) (residueChar w) =
      Iut.logShell (completionAt K w) (residueChar w) := by
    conv_lhs => rw [← hz]
    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
  have h2 := one_le_norm_of_smul_eq hz'
  rw [norm_inv] at h2
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact le_antisymm ((one_le_inv₀ hpos).mp h2) h1

/-- **A unit `z` of the valuation ring with `z·𝓘 ⊆ 𝓘` has `z·𝓘 = 𝓘`**: `z⁻¹` is a limit of
nonnegative powers of `z` (recurrence in the compact group `{‖z‖ = 1}`), and `𝓘` is closed. -/
lemma inv_smul_subset_of_norm_eq_one {z : completionAt K w} (hz1 : ‖z‖ = 1)
    (hzL : z • Iut.logShell (completionAt K w) (residueChar w) ⊆
      Iut.logShell (completionAt K w) (residueChar w)) :
    z⁻¹ • Iut.logShell (completionAt K w) (residueChar w) ⊆
      Iut.logShell (completionAt K w) (residueChar w) := by
  have hclosed := isClosed_logShell_completion w
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
  have hpow : ∀ n : ℕ, ∀ x ∈ Iut.logShell (completionAt K w) (residueChar w),
      z ^ n * x ∈ Iut.logShell (completionAt K w) (residueChar w) := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ, mul_assoc]
      exact ih (z * x) (hzL ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : completionAt K w) 1).tendsto_subseq
    (x := fun n : ℕ => z ^ n) fun n => by
      rw [mem_closedBall_zero_iff, norm_pow, hz1, one_pow]
  have hna : ‖a‖ = 1 := by
    have hn1 : Filter.Tendsto (fun k => ‖z ^ φ k‖) Filter.atTop (nhds ‖a‖) := hlim.norm
    have he : (fun k => ‖z ^ φ k‖) = fun _ => (1 : ℝ) :=
      funext fun k => by rw [norm_pow, hz1, one_pow]
    rw [he] at hn1
    exact tendsto_nhds_unique hn1 tendsto_const_nhds
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [hna]; exact one_ne_zero)
  have hlim1 : Filter.Tendsto (fun k => z ^ φ (k + 1)) Filter.atTop (nhds a) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hu : Filter.Tendsto (fun k => z ^ φ (k + 1) * (z ^ φ k)⁻¹) Filter.atTop (nhds 1) := by
    have := hlim1.mul (hlim.inv₀ ha0)
    rwa [mul_inv_cancel₀ ha0] at this
  have hv : Filter.Tendsto (fun k => z ^ (φ (k + 1) - φ k - 1)) Filter.atTop (nhds z⁻¹) := by
    have := hu.mul_const z⁻¹
    rw [one_mul] at this
    refine this.congr fun k => ?_
    have hk : φ k < φ (k + 1) := hφ (Nat.lt_succ_self k)
    obtain ⟨m, hm⟩ : ∃ m, φ (k + 1) = φ k + m + 1 := ⟨φ (k + 1) - φ k - 1, by omega⟩
    rw [hm, show φ k + m + 1 - φ k - 1 = m by omega, pow_succ, pow_add]
    field_simp
  rintro _ ⟨x, hx, rfl⟩
  exact hclosed.mem_of_tendsto (hv.mul_const x)
    (Filter.Eventually.of_forall fun k => hpow _ x hx)

/-- **Exact equality criterion**: `ord_p y = κ(y)` iff `y·𝓘_w = p^{κ(y)}·𝓘_w` (equality of
sets, not just inclusion). -/
theorem ordp_eq_logShellExp_iff {y : completionAt K w} (hy : y ≠ 0) :
    ordp K w y = (logShellExp w y : ℝ) ↔
      y • Iut.logShell (completionAt K w) (residueChar w) =
        (pw ^ logShellExp w y) • Iut.logShell (completionAt K w) (residueChar w) := by
  set κ := logShellExp w y with hκ
  have hc0 : (pw ^ κ) ≠ 0 := zpow_ne_zero _ (residueChar_ne_zero' w)
  set z : completionAt K w := (pw ^ κ)⁻¹ * y with hz
  have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hy
  have hyz : y = pw ^ κ * z := by rw [hz, mul_inv_cancel_left₀ hc0]
  have hordz : ordp K w z = ordp K w y - κ := by
    rw [hz, ordp_mul w _ _ (inv_ne_zero hc0) hy, ordp_inv, ordp_zpow_residueChar]
    ring
  constructor
  · intro h
    have hnz : ‖z‖ = 1 := by
      rw [norm_eq_rpow_ordp w hz0, hordz, h, sub_self, Real.rpow_zero]
    have hzL : z • Iut.logShell (completionAt K w) (residueChar w) ⊆
        Iut.logShell (completionAt K w) (residueChar w) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z', hz', hxz⟩ := logShellExp_mem hy x hx
      have : z * x = z' := by
        rw [hz, mul_assoc, hxz, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      change z * x ∈ _
      rw [this]
      exact hz'
    have hzL' := inv_smul_subset_of_norm_eq_one hnz hzL
    have hEq : z • Iut.logShell (completionAt K w) (residueChar w) =
        Iut.logShell (completionAt K w) (residueChar w) := by
      refine Set.Subset.antisymm hzL fun x hx => ?_
      exact ⟨z⁻¹ * x, hzL' ⟨x, hx, rfl⟩, by change z * (z⁻¹ * x) = x; field_simp⟩
    rw [hyz, mul_smul, hEq]
  · intro h
    have hEq : z • Iut.logShell (completionAt K w) (residueChar w) =
        Iut.logShell (completionAt K w) (residueChar w) := by
      have : z • Iut.logShell (completionAt K w) (residueChar w) =
          (pw ^ κ)⁻¹ • (y • Iut.logShell (completionAt K w) (residueChar w)) := by
        rw [smul_smul, hz]
      rw [this, h, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hnz := norm_eq_one_of_smul_eq hEq
    have : ordp K w z = 0 := by
      unfold ordp; rw [hnz]; simp
    linarith

/-- **The tame formula** (`p` odd, `e ≤ p − 2`, where `a + b = 0`): `κ(y) = ⌊ord_p y⌋`. -/
theorem logShellExp_eq_floor_of_tame {y : completionAt K w} (hy : y ≠ 0)
    (hodd : Odd (residueChar w)) (htame : ramIdx K w ≤ residueChar w - 2) :
    logShellExp w y = ⌊ordp K w y⌋ := by
  have hp2 : residueChar w ≠ 2 := fun h => by rw [h] at hodd; exact absurd hodd (by decide)
  have hab := logLatticeA_add_B_eq_zero hp2 (ramIdx_pos' w) htame
  have h1 := logShellExp_gt hy
  have h2 := logShellExp_le hy
  rw [hab] at h1 h2
  refine le_antisymm (Int.le_floor.mpr (by simpa using h2)) ?_
  have := Int.floor_le (ordp K w y)
  have h3 : ((⌊ordp K w y⌋ : ℤ) : ℝ) < (logShellExp w y : ℝ) + 1 := by linarith
  have h4 : ⌊ordp K w y⌋ < logShellExp w y + 1 := by exact_mod_cast h3
  omega

end Kappa

/-! ### The scaling exponent on the factor -/

section FactorKappa

open NumberField

universe u

variable {K : Type u} [Field K] [NumberField K] {p : Nat.Primes} {v : Place K}

/-- **The scaling exponents of the completion are those of the factor**: `k` is a scaling
exponent of `y` iff `y·𝓘 ⊆ p^k·𝓘` in the factor. -/
theorem mem_logShellScaleSet_iff (h : IsOver K p v) (y : completionAt K (finPart K v)) (k : ℤ) :
    k ∈ logShellScaleSet (finPart K v) y ↔
      factorMk p v y • factorLogShell p v ⊆ (((p : ℕ) : ℚ_[p]) ^ k) • factorLogShell p v := by
  have hres := h.residueChar_finPart
  have hpe : padicEmb hres (((p : ℕ) : ℚ_[p]) ^ k) =
      ((p : ℕ) : completionAt K (finPart K v)) ^ k := by
    rw [map_zpow₀, map_natCast]
  unfold logShellScaleSet factorLogShell
  simp only [Set.mem_setOf_eq, hres]
  constructor
  · intro H
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨z', hz', hzz⟩ := H z hz
    refine ⟨factorMk p v z', ⟨z', hz', rfl⟩, ?_⟩
    change (((p : ℕ) : ℚ_[p]) ^ k) • factorMk p v z' = factorMk p v y * factorMk p v z
    rw [smul_factorMk h, hpe, ← hzz, map_mul]
  · intro H z hz
    obtain ⟨_, ⟨z', hz', rfl⟩, hzz⟩ := H ⟨factorMk p v z, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z', hz', factorMk_injective p v h ?_⟩
    change (((p : ℕ) : ℚ_[p]) ^ k) • factorMk p v z' = factorMk p v y * factorMk p v z at hzz
    rw [smul_factorMk h, hpe, ← map_mul] at hzz
    exact hzz.symm

/-- **Equality of the scaled log-shells in the factor and in the completion**:
`y·𝓘 = p^k·𝓘` in `Factor K p v` iff in `K_{finPart v}`. -/
theorem smul_factorLogShell_eq_iff (h : IsOver K p v) (y : completionAt K (finPart K v))
    (k : ℤ) :
    factorMk p v y • factorLogShell p v = (((p : ℕ) : ℚ_[p]) ^ k) • factorLogShell p v ↔
      y • Iut.logShell (completionAt K (finPart K v)) p =
        (((p : ℕ) : completionAt K (finPart K v)) ^ k) •
          Iut.logShell (completionAt K (finPart K v)) p := by
  have hres := h.residueChar_finPart
  have hpe : padicEmb hres (((p : ℕ) : ℚ_[p]) ^ k) =
      ((p : ℕ) : completionAt K (finPart K v)) ^ k := by
    rw [map_zpow₀, map_natCast]
  have hinj := Set.image_injective.mpr (factorMk_injective p v h)
  have I1 : factorMk p v '' (y • Iut.logShell (completionAt K (finPart K v)) p) =
      factorMk p v y • factorLogShell p v := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨factorMk p v z, ⟨z, hz, rfl⟩, (map_mul _ _ _).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨y * z, ⟨z, hz, rfl⟩, map_mul _ _ _⟩
  have I2 : factorMk p v '' ((((p : ℕ) : completionAt K (finPart K v)) ^ k) •
      Iut.logShell (completionAt K (finPart K v)) p) =
      (((p : ℕ) : ℚ_[p]) ^ k) • factorLogShell p v := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨factorMk p v z, ⟨z, hz, rfl⟩, ?_⟩
      change (((p : ℕ) : ℚ_[p]) ^ k) • factorMk p v z = _
      rw [smul_factorMk h, hpe]
      rfl
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨((p : ℕ) : completionAt K (finPart K v)) ^ k * z, ⟨z, hz, rfl⟩, ?_⟩
      change factorMk p v _ = (((p : ℕ) : ℚ_[p]) ^ k) • factorMk p v z
      rw [smul_factorMk h, hpe]
  rw [← I1, ← I2]
  exact hinj.eq_iff

/-- **The key orbit lemma on a factor**: for `y ≠ 0` with `κ = κ(y)`, every element `z` of the
log-shell `𝓘` satisfies `p^κ·z ∈ span_{ℤ_p} {g(y·λ) | g ∈ factorAut, λ ∈ 𝓘}`: maximality of `κ`
gives `λ₀ ∈ 𝓘` with `y·λ₀ = p^κ·u₀`, `u₀ ∈ 𝓘 \ p𝓘`, and `factorAut` is transitive on the
primitive vectors of `𝓘` up to `ℤ_p`-combinations (`mem_span_orbit_of_not_mem_smul`). -/
theorem smul_mem_span_factorAut_orbit (h : IsOver K p v) {y : completionAt K (finPart K v)}
    (hy : y ≠ 0) {z : Factor K p v} (hz : z ∈ factorLogShell p v) :
    (((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K v) y) • z ∈ Submodule.span ℤ_[p]
      {x : Factor K p v | ∃ g ∈ factorAut p v, ∃ l ∈ factorLogShell p v,
        x = g (factorMk p v y * l)} := by
  set κ := logShellExp (finPart K v) y with hκ
  have ht0 : ((p : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hsub := (mem_logShellScaleSet_iff h y κ).mp (logShellExp_mem hy)
  have hnsub := fun H => succ_logShellExp_not_mem hy ((mem_logShellScaleSet_iff h y (κ + 1)).mpr H)
  obtain ⟨l0, hl0, hl0'⟩ : ∃ l0 ∈ factorLogShell p v,
      factorMk p v y * l0 ∉ (((p : ℕ) : ℚ_[p]) ^ (κ + 1)) • factorLogShell p v := by
    by_contra hcon
    push Not at hcon
    exact hnsub fun _ ⟨l, hl, hl'⟩ => by rw [← hl']; exact hcon l hl
  obtain ⟨u0, hu0, hu0'⟩ := hsub ⟨l0, hl0, rfl⟩
  have e : factorMk p v y * l0 = (((p : ℕ) : ℚ_[p]) ^ κ) • u0 := by
    simpa [smul_eq_mul] using hu0'.symm
  have hnot : ¬ ∃ x ∈ factorLogShellSubmodule p v, u0 = ((p : ℕ) : ℚ_[p]) • x := by
    rintro ⟨x, hx, rfl⟩
    refine hl0' ⟨x, hx, ?_⟩
    rw [e, smul_smul, ← zpow_add_one₀ ht0]
  have hmem := mem_span_orbit_of_not_mem_smul (factorLogShellSubmodule p v)
    (exists_smul_mem_factorLogShell p v) (u := u0) hu0 hnot (z := z) hz
  let f : Factor K p v →ₗ[ℤ_[p]] Factor K p v :=
    { toFun := fun x => (((p : ℕ) : ℚ_[p]) ^ κ) • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => by
        simp only [padicInt_smul_factor, RingHom.id_apply]
        exact smul_comm _ _ _ }
  have hfz : (((p : ℕ) : ℚ_[p]) ^ κ) • z ∈ (Submodule.span ℤ_[p]
      {x : Factor K p v | ∃ g : Factor K p v ≃ₗ[ℚ_[p]] Factor K p v,
        g '' (factorLogShellSubmodule p v : Set (Factor K p v)) = factorLogShellSubmodule p v ∧
          x = g u0}).map f := Submodule.mem_map_of_mem hmem
  rw [Submodule.map_span] at hfz
  refine Submodule.span_mono ?_ hfz
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨g, hg, l0, hl0, ?_⟩
  change (((p : ℕ) : ℚ_[p]) ^ κ) • g u0 = g (factorMk p v y * l0)
  rw [e, map_smul]

end FactorKappa

/-! ### The exact orbit hull of the packet -/

section Packet

open NumberField

universe u

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι] {p : Nat.Primes}
  {c : ι → Place K}

/-- **`incl_l(y)·⊗𝓘 ⊆ p^{κ(y)}·⊗𝓘`**: the sharp form (with the exact exponent `κ`) of
`incl_smul_tensorLogShell_subset`. -/
theorem incl_smul_tensorLogShell_subset_logShellExp (hc : ∀ j, IsOver K p (c j)) (l : ι)
    {y : completionAt K (finPart K (c l))} (hy : y ≠ 0) :
    incl p c l (finPart K (c l)) (hW hc l) y • tensorLogShell p c ⊆
      (((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y) • tensorLogShell p c := by
  classical
  set t : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y with ht
  have hsub := (mem_logShellScaleSet_iff (hc l) y _).mp (logShellExp_mem hy)
  rintro _ ⟨z, hz, rfl⟩
  have key : ∀ z ∈ tensorLogShell p c,
      incl p c l (finPart K (c l)) (hW hc l) y * z ∈ t • tensorLogShell p c := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      obtain ⟨u, hu, hub⟩ := hsub ⟨(b l : Factor K p (c l)), (b l).2, rfl⟩
      rw [incl_mul_tprod]
      have hub' : factorMk p (c l) y * (b l : Factor K p (c l)) = t • u := by
        simpa [smul_eq_mul, ht] using hub.symm
      rw [hub']
      have hupd : Function.update (fun j => (b j : Factor K p (c j))) l (t • u) =
          Function.update (Function.update (fun j => (b j : Factor K p (c j))) l u) l
            (t • (Function.update (fun j => (b j : Factor K p (c j))) l u) l) := by
        simp
      rw [hupd, MultilinearMap.map_update_smul, Function.update_eq_self]
      refine ⟨_, Submodule.subset_span ⟨fun j => ⟨Function.update
        (fun j => (b j : Factor K p (c j))) l u j, ?_⟩, rfl⟩, rfl⟩
      by_cases hj : j = l
      · subst hj; rw [Function.update_self]; exact hu
      · rw [Function.update_of_ne hj]; exact (b j).2
    | zero => rw [mul_zero]; exact ⟨0, (Submodule.span ℤ_[p] _).zero_mem, smul_zero _⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨u₁, hu₁, e₁⟩ := h₁
      obtain ⟨u₂, hu₂, e₂⟩ := h₂
      refine ⟨u₁ + u₂, (Submodule.span ℤ_[p] _).add_mem hu₁ hu₂, ?_⟩
      beta_reduce at e₁ e₂ ⊢
      rw [smul_add, e₁, e₂, mul_add]
    | smul r z _ hz' =>
      obtain ⟨u, hu, e⟩ := hz'
      refine ⟨r • u, (Submodule.span ℤ_[p] _).smul_mem r hu, ?_⟩
      beta_reduce at e ⊢
      rw [padicInt_smul_def, padicInt_smul_def, mul_smul_comm, ← e, smul_comm]
  exact key z hz

variable (p c) in
/-- **The orbit union** `⋃_{φ ∈ tensorAut} φ(X·⊗𝓘)` of a scaled tensor product of log-shells
under the (Ind2)-indeterminacy automorphisms. -/
def orbitUnion (X : Tensor K (.finite p) c) : Set (Tensor K (.finite p) c) :=
  ⋃ φ ∈ tensorAut p c, φ '' (X • tensorLogShell p c)

/-- **Lower bound**: `p^{κ(y)}·⊗𝓘` lies in the `ℤ_p`-span of the orbit union of
`incl_l(y)·⊗𝓘`. For the pure tensors `⊗ b_i` this is the factor lemma
`smul_mem_span_factorAut_orbit` applied in the `l`-th slot (with `g_i = id` for `i ≠ l`). -/
theorem smul_tensorLogShell_subset_span_orbitUnion (hc : ∀ j, IsOver K p (c j)) (l : ι)
    {y : completionAt K (finPart K (c l))} (hy : y ≠ 0) :
    (((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y) • tensorLogShell p c ⊆
      (Submodule.span ℤ_[p] (orbitUnion p c (incl p c l (finPart K (c l)) (hW hc l) y)) :
        Set (Tensor K (.finite p) c)) := by
  classical
  set X := incl p c l (finPart K (c l)) (hW hc l) y with hX
  set t : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y with ht
  have key : ∀ x ∈ tensorLogShell p c, t • x ∈ Submodule.span ℤ_[p] (orbitUnion p c X) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      let b' : ∀ j, Factor K p (c j) := fun j => (b j : Factor K p (c j))
      let Θ : Factor K p (c l) →ₗ[ℤ_[p]] Tensor K (.finite p) c :=
        { toFun := fun f => PiTensorProduct.tprod ℚ_[p] (Function.update b' l f)
          map_add' := fun f g => MultilinearMap.map_update_add _ _ _ _ _
          map_smul' := fun r f => by
            simp only [RingHom.id_apply]
            rw [padicInt_smul_factor, MultilinearMap.map_update_smul]
            rfl }
      have hΘ : Θ (t • b' l) = t • PiTensorProduct.tprod ℚ_[p] b' := by
        change PiTensorProduct.tprod ℚ_[p] (Function.update b' l (t • b' l)) = _
        rw [MultilinearMap.map_update_smul, Function.update_eq_self]
      have h1 := smul_mem_span_factorAut_orbit (hc l) hy (b l).2
      have h2 : Θ (t • b' l) ∈ Submodule.span ℤ_[p] (Θ '' {x : Factor K p (c l) |
          ∃ g ∈ factorAut p (c l), ∃ l' ∈ factorLogShell p (c l),
            x = g (factorMk p (c l) y * l')}) := by
        rw [← Submodule.map_span]
        exact Submodule.mem_map_of_mem h1
      rw [← hΘ]
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨g, hg, l', hl', rfl⟩, rfl⟩
      let G : ∀ j, Factor K p (c j) ≃ₗ[ℚ_[p]] Factor K p (c j) :=
        Function.update (fun j => LinearEquiv.refl ℚ_[p] (Factor K p (c j))) l g
      have hG : ∀ j, G j ∈ factorAut p (c j) := by
        intro j
        rcases eq_or_ne j l with rfl | hne
        · simpa [G] using hg
        · simp [G, Function.update_of_ne hne, factorAut]
      have hmem : PiTensorProduct.tprod ℚ_[p] (Function.update b' l l') ∈ tensorLogShell p c := by
        refine Submodule.subset_span ⟨fun j => ⟨Function.update b' l l' j, ?_⟩, rfl⟩
        rcases eq_or_ne j l with rfl | hne
        · rw [Function.update_self]; exact hl'
        · rw [Function.update_of_ne hne]; exact (b j).2
      refine Set.mem_iUnion₂.mpr ⟨_, ⟨G, hG, rfl⟩, ?_⟩
      refine ⟨X * PiTensorProduct.tprod ℚ_[p] (Function.update b' l l'),
        ⟨_, hmem, rfl⟩, ?_⟩
      rw [hX, incl_mul_tprod, PiTensorProduct.congr_tprod]
      change _ = PiTensorProduct.tprod ℚ_[p] (Function.update b' l _)
      congr 1
      funext i
      rcases eq_or_ne i l with rfl | hne
      · simp [G]
      · simp [G, Function.update_of_ne hne]
    | zero => rw [smul_zero]; exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => rw [smul_add]; exact add_mem h₁ h₂
    | smul r x _ hx' =>
      rw [smul_comm]
      exact Submodule.smul_mem _ r hx'
  rintro _ ⟨x, hx, rfl⟩
  exact key x hx

/-- **Upper bound**: the orbit union of `incl_l(y)·⊗𝓘` lies in `p^{κ(y)}·⊗𝓘` (`φ` is
`ℚ_p`-linear and preserves `⊗𝓘`). -/
theorem orbitUnion_subset_smul_tensorLogShell (hc : ∀ j, IsOver K p (c j)) (l : ι)
    {y : completionAt K (finPart K (c l))} (hy : y ≠ 0) :
    orbitUnion p c (incl p c l (finPart K (c l)) (hW hc l) y) ⊆
      (((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y) • tensorLogShell p c := by
  refine Set.iUnion₂_subset fun φ hφ => ?_
  rw [← image_smul_tensorLogShell (tensorAut_subset_latticeAut p c hφ)]
  exact Set.image_mono (incl_smul_tensorLogShell_subset_logShellExp hc l hy)

/-- A scalar `t ∈ ℚ_p` acts on a set of the packet as its image in the packet. -/
lemma algebraMap_smul_set_finite (t : ℚ_[p]) (S : Set (Tensor K (.finite p) c)) :
    algebraMap ℚ_[p] (Tensor K (.finite p) c) t • S = t • S := by
  ext x
  simp only [Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, Algebra.smul_def t y⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (Algebra.smul_def t y).symm⟩

/-- **The regions `b·(R_I)^∼` are `ℤ_p`-submodules**: a subset of `b·(R_I)^∼` spans a
submodule inside it. -/
lemma span_subset_smul_integral {S : Set (Tensor K (.finite p) c)} {b : Tensor K (.finite p) c}
    (hS : S ⊆ b • integral p c) :
    (Submodule.span ℤ_[p] S : Set (Tensor K (.finite p) c)) ⊆ b • integral p c := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨0, (integralClosure ℤ_[p] (Tensor K (.finite p) c)).zero_mem, mul_zero b⟩
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨a₁, ha₁, rfl⟩ := h₁
    obtain ⟨a₂, ha₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, (integralClosure ℤ_[p] (Tensor K (.finite p) c)).add_mem ha₁ ha₂,
      smul_add b a₁ a₂⟩
  | smul r x _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    refine ⟨r • a, (integralClosure ℤ_[p] (Tensor K (.finite p) c)).smul_mem ha r, ?_⟩
    change b * ((r : ℚ_[p]) • a) = (r : ℚ_[p]) • (b * a)
    rw [Algebra.smul_def, Algebra.smul_def]
    ring

/-- **The Exact Orbit Hull Theorem** (all primes `p`, tame or wild, odd or `2`): for
`y ≠ 0` in the completion at the `l`-th place and `x = incl_l(y)`,

`hull(⋃_{φ ∈ tensorAut} φ(x·⊗𝓘)) = p^{κ(y)}·hull(⊗𝓘)`,

with `κ(y) = logShellExp` the largest `k` with `y·𝓘_{c l} ⊆ p^k·𝓘_{c l}`. -/
theorem leastHull_orbitUnion_eq (hc : ∀ j, IsOver K p (c j)) (l : ι)
    {y : completionAt K (finPart K (c l))} (hy : y ≠ 0) :
    LocalTheory.leastHull (.finite p) c
        (orbitUnion p c (incl p c l (finPart K (c l)) (hW hc l) y)) =
      (((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y) •
        LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  set t : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ logShellExp (finPart K (c l)) y with ht
  have hS := orbitUnion_subset_smul_tensorLogShell hc l hy
  have hT := smul_tensorLogShell_subset_span_orbitUnion hc l hy
  have h1 : LocalTheory.leastHull (.finite p) c
        (orbitUnion p c (incl p c l (finPart K (c l)) (hW hc l) y)) =
      LocalTheory.leastHull (.finite p) c (t • tensorLogShell p c) := by
    ext x
    simp only [LocalTheory.leastHull, Set.mem_iInter]
    constructor
    · intro hx b hb hLb
      exact hx b hb (hS.trans hLb)
    · intro hx b hb hOb
      exact hx b hb (hT.trans (span_subset_smul_integral hOb))
  have ht0 : t ≠ 0 := zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have hunit : IsUnit (algebraMap ℚ_[p] (Tensor K (.finite p) c) t) :=
    (isUnit_iff_ne_zero.mpr ht0).map _
  rw [h1, ← algebraMap_smul_set_finite,
    LocalTheory.leastHull_units_smul hunit (LocalTheory.shell_admissible p c),
    algebraMap_smul_set_finite]

/-- **The Exact Orbit Hull Theorem at an arbitrary place `w` of the `l`-th factor**
(`c l = w`): `hull(⋃_φ φ(incl_l(y)·⊗𝓘)) = p^{κ_w(y)}·hull(⊗𝓘)`. -/
theorem leastHull_orbitUnion_incl (hc : ∀ j, IsOver K p (c j)) (l : ι) (w : FinitePlace K)
    (h : c l = Place.finite w) {y : completionAt K w} (hy : y ≠ 0) :
    LocalTheory.leastHull (.finite p) c (orbitUnion p c (incl p c l w h y)) =
      (((p : ℕ) : ℚ_[p]) ^ logShellExp w y) •
        LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  obtain rfl : w = finPart K (c l) := eq_finPart h
  exact leastHull_orbitUnion_eq hc l hy

/-- `algebraMap(p^n) = p^n` as a unit of the packet. -/
lemma algebraMap_natCast_zpow_eq_unit (hc : ∀ j, IsOver K p (c j)) (l : ι) (n : ℤ) :
    algebraMap ℚ_[p] (Tensor K (.finite p) c) (((p : ℕ) : ℚ_[p]) ^ n) =
      ((primeUnit p c ^ n : (Tensor K (.finite p) c)ˣ) : Tensor K (.finite p) c) := by
  rw [← incl_padicEmb hc l, map_zpow₀, map_natCast, incl_natCast_prime_zpow]

/-- **The log-volume of `p^n·X`**: `μ^log(p^n·X) = −n·log p + μ^log(X)` for admissible `X`. -/
theorem componentVol_smul_padic_zpow (hc : ∀ j, IsOver K p (c j)) (l : ι) (n : ℤ)
    {X : Set (Tensor K (.finite p) c)} (hX : X ∈ admissible (.finite p) c) :
    componentVol (.finite p) c ((((p : ℕ) : ℚ_[p]) ^ n) • X) =
      -(n : ℝ) * Real.log p + componentVol (.finite p) c X := by
  have hunit : IsUnit (algebraMap ℚ_[p] (Tensor K (.finite p) c) (((p : ℕ) : ℚ_[p]) ^ n)) := by
    rw [algebraMap_natCast_zpow_eq_unit hc l n]
    exact Units.isUnit _
  rw [← algebraMap_smul_set_finite, componentVol_units_smul hunit (admissible_haar_pos hX)
    (admissible_haar_lt_top hX), algebraMap_natCast_zpow_eq_unit hc l n]
  have hd : (0 : ℝ) < Module.finrank ℚ_[p] (Tensor K (.finite p) c) := by
    exact_mod_cast finrank_tensor_finite_pos p hc
  have h1 := componentVol_units_smul_integral (primeUnit p c ^ n)
  have h2 := log_unitModulus_zpow (primeUnit p c) n
  have h3 := log_unitModulus_primeUnit hc
  change componentVol (.finite p) c (_ • integral p c) + _ = _
  rw [h1, h2, h3]
  field_simp

/-- **The log-volume of an elementary scaling**: `μ^log(incl_l(y)·(R_I)^∼) = −ord_p(y)·log p`. -/
theorem componentVol_incl_smul_integral (hc : ∀ j, IsOver K p (c j)) (l : ι)
    (w : FinitePlace K) (h : c l = Place.finite w) {y : completionAt K w} (hy : y ≠ 0) :
    componentVol (.finite p) c (incl p c l w h y • integral p c) =
      -(ordp K w y) * Real.log p := by
  classical
  obtain rfl : w = finPart K (c l) := eq_finPart h
  set W : ι → FinitePlace K := fun i => finPart K (c i) with hWdef
  have hWi : ∀ i, c i = Place.finite (W i) := hW hc
  set g : ∀ i, completionAt K (W i) := fun i => 1 with hg
  have hprod : (∏ i, incl p c i (W i) (hWi i) (Function.update g l y i)) =
      incl p c l (finPart K (c l)) h y := by
    rw [prod_incl_update W hWi g l y]
    have : ∏ i ∈ Finset.univ.erase l, incl p c i (W i) (hWi i) (g i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [hg]
    rw [this, mul_one]
  have hne : ∀ i, Function.update g l y i ≠ 0 :=
    update_ne_zero W g (fun i => one_ne_zero) l y hy
  have := componentVol_prod_incl_smul_integral hc W hWi _ hne
  rw [hprod, sum_ordp_update] at this
  have h0 : ∑ i, ordp K (W i) (g i) = 0 := Finset.sum_eq_zero fun i _ => by simp [hg, ordp]
  have h1 : ordp K (W l) (g l) = 0 := by simp [hg, ordp]
  rw [h0, h1] at this
  simpa using this

end Packet

section Integrality

open NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- **`ord_p` takes values in `e⁻¹·ℤ`**: for `x ≠ 0` in `K_w`, `ord_p x = m/e_w` with `m ∈ ℤ`. -/
lemma exists_ordp_eq_int_div (w : FinitePlace K) {x : completionAt K w} (hx : x ≠ 0) :
    ∃ m : ℤ, ordp K w x = (m : ℝ) / ramIdx K w := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v x = WithZero.exp m :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  exact ⟨-m, by rw [ordp_eq_of_valued w x m hm]; push_cast; ring⟩

/-- In an unramified completion `ord_p` takes integer values. -/
lemma exists_ordp_eq_int_of_ramIdx_eq_one (w : FinitePlace K) (he : ramIdx K w = 1)
    {x : completionAt K w} (hx : x ≠ 0) : ∃ m : ℤ, ordp K w x = m := by
  obtain ⟨m, hm⟩ := exists_ordp_eq_int_div w hx
  exact ⟨m, by rw [hm, he]; simp⟩

end Integrality

end LocalConstruct

namespace WallEquiv

open Wall NumberField

noncomputable section

variable (D : InitialThetaData.{0})

/-- **The place of the distinguished label** `j = i + 1` of a tuple `c` at the prime `p`: the
finite place `σ(c j)` of `K` whose completion carries the theta value `q_{v_j}^{j²}`. -/
def ind2Place (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    FinitePlace D.Kt :=
  LocalTheory.sectPlace D.placeSect (c (InitialThetaData.distinguished (nC D) i))

/-- **The theta value** `q_{v_j}^{j²} ∈ K_{v_j}` at the distinguished label. -/
def ind2Elt (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    completionAt D.Kt (ind2Place D i p c) :=
  D.qroot (ind2Place D i p c) ^ (i.1 + 1) ^ 2

/-- **The lattice scaling exponent `κ`** of the theta value `q_{v_j}^{j²}` relative to the
log-shell `𝓘_{v_j}` (`LocalConstruct.logShellExp`): the largest integer `k` with
`q^{j²}·𝓘 ⊆ p^k·𝓘`. -/
def ind2Exp (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) : ℤ :=
  LocalConstruct.logShellExp (ind2Place D i p c) (ind2Elt D i p c)

variable {D}

lemma ind2Elt_ne_zero (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Elt D i p c ≠ 0 :=
  pow_ne_zero _ (D.qroot_ne_zero _)

lemma residueChar_ind2Place (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    residueChar (ind2Place D i p c) = p :=
  LocalTheory.residueChar_sectPlace D.placeSect _

lemma tuple_isOver'' (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ∀ j, LocalConstruct.IsOver D.Kt p (LocalTheory.tuple D.placeSect _ c j) :=
  LocalTheory.tuple_isOver D.placeSect p c

/-- The scaling element of the theta-pilot component is `incl_j(q_{v_j}^{j²})`. -/
lemma scaleElt_eq_incl (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    D.scaleElt (nC D) i p c =
      LocalConstruct.incl p (LocalTheory.tuple D.placeSect _ c)
        (InitialThetaData.distinguished (nC D) i) (ind2Place D i p c)
        (LocalTheory.tuple_finite D.placeSect c _) (ind2Elt D i p c) := rfl

/-- **The theta-pilot component at a prime is an orbit union**: the union of the images of
`q^{j²}·⊗𝓘` under the (Ind2)-automorphisms `tensorAut`. -/
lemma thetaComponent_eq_orbitUnion (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    D.thetaComponent (nC D) i (.finite p) c =
      LocalConstruct.orbitUnion p (LocalTheory.tuple D.placeSect _ c)
        (D.scaleElt (nC D) i p c) := by
  change D.thetaFinite (nC D) i p c = _
  rw [D.thetaFinite_eq]
  rfl

/-- **The hull of the theta-pilot component, exactly**: `hull(Θ_{i,p,c}) = p^κ·hull(⊗𝓘)`. -/
theorem leastHull_thetaComponent (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
        (D.thetaComponent (nC D) i (.finite p) c) =
      (((p : ℕ) : ℚ_[p]) ^ ind2Exp D i p c) •
        LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  rw [thetaComponent_eq_orbitUnion, scaleElt_eq_incl]
  exact LocalConstruct.leastHull_orbitUnion_incl (tuple_isOver'' i p c) _ _ _
    (ind2Elt_ne_zero i p c)

/-- **The exact closed form of the (Ind2)-term**:
`ind2Term = (ord_p(q_{v_j}^{j²}) − κ)·log p`, `κ` the lattice scaling exponent. -/
theorem ind2Term_eq (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c =
      (ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) - (ind2Exp D i p c : ℝ)) *
        Real.log p := by
  have hc := tuple_isOver'' i p c
  have hH := LocalTheory.leastHull_admissible (LocalTheory.shell_admissible p
    (LocalTheory.tuple D.placeSect _ c))
  have hs := D.isUnit_scaleElt _ i p c
  have h1 := LocalConstruct.componentVol_smul_padic_zpow hc
    (InitialThetaData.distinguished (nC D) i) (ind2Exp D i p c) hH
  have h2 := LocalConstruct.componentVol_units_smul hs
    (LocalConstruct.admissible_haar_pos hH) (LocalConstruct.admissible_haar_lt_top hH)
  have h3 := LocalConstruct.componentVol_incl_smul_integral hc
    (InitialThetaData.distinguished (nC D) i) (ind2Place D i p c)
    (LocalTheory.tuple_finite D.placeSect c _) (ind2Elt_ne_zero i p c)
  have hA : LocalTheory.componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
      ((((p : ℕ) : ℚ_[p]) ^ ind2Exp D i p c) •
        LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) =
      -(ind2Exp D i p c : ℝ) * Real.log p + LocalTheory.componentVol D.Kt (.finite p)
        (LocalTheory.tuple D.placeSect _ c) (LocalTheory.leastHull (.finite p)
          (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) := h1
  have h3' : LocalConstruct.componentVol (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (D.scaleElt (nC D) i p c •
        LocalConstruct.integralAt (.finite p) (LocalTheory.tuple D.placeSect _ c)) =
      -(ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)) * Real.log p := h3
  have hB : LocalTheory.componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (D.scaleElt (nC D) i p c •
        LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) =
      -(ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)) * Real.log p +
        LocalTheory.componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (LocalTheory.leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
            (LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c))) := by
    rw [← h3']
    exact h2
  unfold ind2Term
  rw [leastHull_thetaComponent, hA, hB]
  ring

lemma log_prime_pos (p : Nat.Primes) : 0 < Real.log (p : ℕ) :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)

/-- **`κ ≤ ord_p(q^{j²})`**, from `ind2Term ≥ 0` and the closed form. -/
theorem ind2Exp_le_ordp (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    (ind2Exp D i p c : ℝ) ≤ ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) := by
  have h := ind2Term_nonneg D i p c
  rw [ind2Term_eq] at h
  have := (mul_nonneg_iff_of_pos_right (log_prime_pos p)).mp h
  linarith

/-- **Exact vanishing criterion**: `ind2Term = 0` iff `ord_p(q^{j²}) = κ`; in particular
`ord_p(q^{j²})` must be an integer. -/
theorem ind2Term_eq_zero_iff (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c = 0 ↔
      ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) = (ind2Exp D i p c : ℝ) := by
  rw [ind2Term_eq, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (log_prime_pos p).ne'

/-- **Vanishing forces integrality**: if `ind2Term = 0` then `ord_p(q^{j²}) ∈ ℤ`. -/
theorem exists_int_ordp_of_ind2Term_eq_zero {i : Fin (nC D)} {p : Nat.Primes}
    {c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)}
    (h : ind2Term D i p c = 0) :
    ∃ k : ℤ, ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) = k :=
  ⟨_, (ind2Term_eq_zero_iff i p c).mp h⟩

/-- **General upper bound, independent of the size of `ord_w(q_w)`**:
`ind2Term < (a + b + 1)·log p`, with Mochizuki's exponents `a, b` of the place of the
distinguished label (IUT IV, Proposition 1.2(i)). -/
theorem ind2Term_lt (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c <
      (logLatticeA (residueChar (ind2Place D i p c))
          (ramIdx D.Kt (ind2Place D i p c)) +
        logLatticeB (residueChar (ind2Place D i p c))
          (ramIdx D.Kt (ind2Place D i p c)) + 1) * Real.log p := by
  rw [ind2Term_eq]
  refine mul_lt_mul_of_pos_right ?_ (log_prime_pos p)
  have := LocalConstruct.logShellExp_gt (ind2Elt_ne_zero i p c)
  unfold ind2Exp
  linarith

/-- **The explicit upper bound** (`logLatticeA_add_B_le`, `logLatticeA_add_B_eq_zero`):
`ind2Term < log p + (3 + log e)` if `p − 2 < e`, and `ind2Term < log p` otherwise, where `e`
is the ramification index of the place of the distinguished label. Independent of `ord_w(q_w)`. -/
theorem ind2Term_lt_log_add (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c <
      Real.log p + (if (p : ℕ) - 2 < ramIdx D.Kt (ind2Place D i p c) then
        3 + Real.log (ramIdx D.Kt (ind2Place D i p c)) else 0) := by
  have h1 := ind2Term_lt i p c
  have h2 := LocalConstruct.logLattice_term_le p (ind2Place D i p c)
    (residueChar_ind2Place i p c)
  nlinarith [h1, h2]

/-- **Lower bound by the fractional part**: `κ ≤ ⌊ord_p(q^{j²})⌋`, so
`{ord_p(q^{j²})}·log p ≤ ind2Term`, at every prime (tame or wild, odd or `2`). -/
theorem fract_mul_log_le_ind2Term (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    Int.fract (ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)) * Real.log p ≤
      ind2Term D i p c := by
  rw [ind2Term_eq]
  refine mul_le_mul_of_nonneg_right ?_ (log_prime_pos p).le
  have h1 : ind2Exp D i p c ≤ ⌊ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)⌋ :=
    Int.le_floor.mpr (ind2Exp_le_ordp i p c)
  have h2 : (ind2Exp D i p c : ℝ) ≤
      (⌊ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)⌋ : ℝ) := by exact_mod_cast h1
  rw [← Int.self_sub_floor]
  linarith

/-- **The tame formula** at an odd prime with `e ≤ p − 2`: `κ = ⌊ord_p(q^{j²})⌋`. -/
theorem ind2Exp_eq_floor_of_tame (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hodd : Odd (p : ℕ)) (htame : ramIdx D.Kt (ind2Place D i p c) ≤ (p : ℕ) - 2) :
    ind2Exp D i p c = ⌊ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)⌋ := by
  have hres := residueChar_ind2Place i p c
  exact LocalConstruct.logShellExp_eq_floor_of_tame (ind2Elt_ne_zero i p c)
    (by rw [hres]; exact hodd) (by rw [hres]; exact htame)

/-- **The tame odd-prime formula**: for `p` odd and `e ≤ p − 2`,
`ind2Term = {ord_p(q^{j²})}·log p`. -/
theorem ind2Term_eq_fract_of_tame (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hodd : Odd (p : ℕ)) (htame : ramIdx D.Kt (ind2Place D i p c) ≤ (p : ℕ) - 2) :
    ind2Term D i p c =
      Int.fract (ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)) * Real.log p := by
  rw [ind2Term_eq, ind2Exp_eq_floor_of_tame i p c hodd htame, Int.self_sub_floor]

/-- **In the tame case `ind2Term < log p`.** -/
theorem ind2Term_lt_log_of_tame (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hodd : Odd (p : ℕ)) (htame : ramIdx D.Kt (ind2Place D i p c) ≤ (p : ℕ) - 2) :
    ind2Term D i p c < Real.log p := by
  rw [ind2Term_eq_fract_of_tame i p c hodd htame]
  exact mul_lt_of_lt_one_left (log_prime_pos p) (Int.fract_lt_one _)

/-- **Unconditional vanishing at an unramified place, `p` odd**: if the place of the
distinguished label is unramified (`e = 1`), then `ind2Term = 0`, even if `p` is a bad residue
characteristic and `q_v^{j²} ∉ ℚ_p`. (At `p = 2` this fails for the local log-shell in
general; see `ind2Term_two_unramified`.) -/
theorem ind2Term_eq_zero_of_unramified (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hodd : Odd (p : ℕ)) (hram : ramIdx D.Kt (ind2Place D i p c) = 1) :
    ind2Term D i p c = 0 := by
  have hp2 : (p : ℕ) ≠ 2 := fun h => by rw [h] at hodd; exact absurd hodd (by decide)
  have hp3 : 3 ≤ (p : ℕ) := by have := p.2.two_le; omega
  rw [ind2Term_eq_fract_of_tame i p c hodd (by rw [hram]; omega)]
  obtain ⟨m, hm⟩ := LocalConstruct.exists_ordp_eq_int_of_ramIdx_eq_one _ hram
    (ind2Elt_ne_zero i p c)
  rw [hm, Int.fract_intCast, zero_mul]

/-- **Vanishing where the theta value is trivial**: if `q_v = 1` at the place of the
distinguished label (in particular at every non-bad place), `ind2Term = 0` at every prime,
including `p = 2` and the bad residue characteristics. -/
theorem ind2Term_eq_zero_of_qroot_eq_one (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hq : D.qroot (ind2Place D i p c) = 1) : ind2Term D i p c = 0 := by
  have hy : ind2Elt D i p c = 1 := by unfold ind2Elt; rw [hq, one_pow]
  have h0 : ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) = 0 := by
    rw [hy]; simp [ordp]
  have hle := ind2Exp_le_ordp i p c
  have hge : (0 : ℤ) ≤ ind2Exp D i p c :=
    LocalConstruct.le_logShellExp (ind2Elt_ne_zero i p c) (k := 0) fun z hz =>
      ⟨z, hz, by rw [hy]; simp⟩
  rw [ind2Term_eq, h0]
  have : ind2Exp D i p c = 0 := by
    rw [h0] at hle
    have : ind2Exp D i p c ≤ 0 := by exact_mod_cast hle
    omega
  rw [this]
  simp

/-- **`p = 2`, unramified distinguished place**: here `a = 2`, `b = 0`, and `ord_p(q^{j²})`, `κ`
are integers, so `ind2Term ∈ {0, log 2, 2·log 2}`. (Vanishing is not forced at `p = 2`:
for an unramified `K_w ≠ ℚ_2`, `log(1 + 2𝓞)` is `2·(x − x²)` modulo `4𝓞`, so `𝓘_w` is not an
`𝓞_w`-module, and `κ(y) < ord_2 y` for a unit `y` whose residue is not in `𝔽_2`.) -/
theorem ind2Term_two_unramified (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hp : (p : ℕ) = 2) (hram : ramIdx D.Kt (ind2Place D i p c) = 1) :
    ∃ n : ℕ, n < 3 ∧ ind2Term D i p c = n * Real.log p := by
  have hlt := ind2Term_lt i p c
  rw [residueChar_ind2Place, hram] at hlt
  have hab : logLatticeA (p : ℕ) 1 + logLatticeB (p : ℕ) 1 + 1 = 3 := by
    rw [hp]
    unfold logLatticeA logLatticeB
    norm_num
  rw [hab] at hlt
  obtain ⟨m, hm⟩ := LocalConstruct.exists_ordp_eq_int_of_ramIdx_eq_one _ hram
    (ind2Elt_ne_zero i p c)
  have hκ := ind2Exp_le_ordp i p c
  rw [hm] at hκ
  have hκ' : ind2Exp D i p c ≤ m := by exact_mod_cast hκ
  have hterm : ind2Term D i p c = ((m - ind2Exp D i p c : ℤ) : ℝ) * Real.log p := by
    rw [ind2Term_eq, hm]; push_cast; ring
  have hlt' : ((m - ind2Exp D i p c : ℤ) : ℝ) < 3 := by
    rw [hterm] at hlt
    exact lt_of_mul_lt_mul_right hlt (log_prime_pos p).le
  refine ⟨(m - ind2Exp D i p c).toNat, ?_, ?_⟩
  · have : m - ind2Exp D i p c < 3 := by exact_mod_cast hlt'
    omega
  · rw [hterm]
    congr 1
    have : (0 : ℤ) ≤ m - ind2Exp D i p c := by omega
    exact_mod_cast (Int.toNat_of_nonneg this).symm

/-- **The `q`-order is not an integer at a bad place**: at a place `v ∣ w` over `V(F)^bad`,
`ord_p(q_v^m) = m·ord_w(q_w)/(2ℓ e_w)` is not an integer when `ℓ ∤ m`
(`ℓ ∤ ord_w(q_w)`, `InitialThetaData.coprime_qOrder`). -/
theorem not_exists_int_ordp_qroot_pow (v : FinitePlace D.Kt) (w : FinitePlace D.F)
    (h : (Place.finite v).LiesOver (Place.finite w))
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) (m : ℕ) (hm : ¬ D.ℓ ∣ m) :
    ¬ ∃ k : ℤ, ordp D.Kt v (D.qroot v ^ m) = k := by
  rintro ⟨k, hk⟩
  have hℓ : D.ℓ.Prime := D.prime.ℓ_prime
  have hew : (0 : ℝ) < ramIdx D.F w := by exact_mod_cast ramIdx_pos' w
  have hℓ0 : (0 : ℝ) < D.ℓ := by exact_mod_cast hℓ.pos
  rw [ordp_pow', D.ordp_qroot v w h hw] at hk
  have hk' : ((m * D.qOrder w hw : ℕ) : ℝ) = ((k * (2 * D.ℓ * ramIdx D.F w) : ℤ) : ℝ) := by
    push_cast
    rw [← hk]
    field_simp
  have hk'' : ((m * D.qOrder w hw : ℕ) : ℤ) = k * (2 * D.ℓ * ramIdx D.F w) := by
    exact_mod_cast hk'
  have hdvd : (D.ℓ : ℤ) ∣ ((m * D.qOrder w hw : ℕ) : ℤ) :=
    ⟨k * (2 * ramIdx D.F w), by rw [hk'']; ring⟩
  have hdvd' : D.ℓ ∣ m * D.qOrder w hw := Int.natCast_dvd_natCast.mp hdvd
  rcases hℓ.dvd_mul.mp hdvd' with h1 | h1
  · exact hm h1
  · exact hℓ.ne_one (Nat.Coprime.eq_one_of_dvd (D.coprime_qOrder w hw) h1)

/-- **At a bad place, `ℓ` divides the ramification index of `K_v`**: `ord_p(q_v) = ord_w(q_w)/
(2ℓ e_w)` lies in `e_v⁻¹ℤ` and `ℓ ∤ ord_w(q_w)`. In particular `K_v/ℚ_p` is ramified there. -/
theorem ell_dvd_ramIdx_of_bad (v : FinitePlace D.Kt) (w : FinitePlace D.F)
    (h : (Place.finite v).LiesOver (Place.finite w))
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) : D.ℓ ∣ ramIdx D.Kt v := by
  have hℓ : D.ℓ.Prime := D.prime.ℓ_prime
  obtain ⟨μ, hμ⟩ := LocalConstruct.exists_ordp_eq_int_div v (D.qroot_ne_zero v)
  have hew : (0 : ℝ) < ramIdx D.F w := by exact_mod_cast ramIdx_pos' w
  have hev : (0 : ℝ) < ramIdx D.Kt v := by exact_mod_cast ramIdx_pos' v
  have hℓ0 : (0 : ℝ) < D.ℓ := by exact_mod_cast hℓ.pos
  have h2 := D.ordp_qroot v w h hw
  rw [hμ] at h2
  have h3 : ((D.qOrder w hw * ramIdx D.Kt v : ℕ) : ℝ) =
      ((μ * (2 * D.ℓ * ramIdx D.F w) : ℤ) : ℝ) := by
    push_cast
    field_simp at h2
    linarith
  have h4 : ((D.qOrder w hw * ramIdx D.Kt v : ℕ) : ℤ) = μ * (2 * D.ℓ * ramIdx D.F w) := by
    exact_mod_cast h3
  have hdvd : (D.ℓ : ℤ) ∣ ((D.qOrder w hw * ramIdx D.Kt v : ℕ) : ℤ) :=
    ⟨μ * (2 * ramIdx D.F w), by rw [h4]; ring⟩
  rcases hℓ.dvd_mul.mp (Int.natCast_dvd_natCast.mp hdvd) with h1 | h1
  · exact absurd (Nat.Coprime.eq_one_of_dvd (D.coprime_qOrder w hw) h1) hℓ.ne_one
  · exact h1

/-- **At a bad place `ramIdx ≠ 1`** (`ℓ ≥ 5` divides it): the unramified vanishing of
`ind2Term_eq_zero_of_unramified` never applies at the bad places of genuine initial Θ-data. -/
theorem ramIdx_ne_one_of_bad (v : FinitePlace D.Kt) (w : FinitePlace D.F)
    (h : (Place.finite v).LiesOver (Place.finite w))
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) : ramIdx D.Kt v ≠ 1 := fun h1 => by
  have := ell_dvd_ramIdx_of_bad v w h hw
  rw [h1] at this
  exact D.prime.ℓ_prime.ne_one (Nat.dvd_one.mp this)

lemma not_dvd_ell_sq (i : Fin (nC D)) : ¬ D.ℓ ∣ (i.1 + 1) ^ 2 := by
  have hℓ : D.ℓ.Prime := D.prime.ℓ_prime
  intro h
  have h1 : D.ℓ ∣ i.1 + 1 := hℓ.dvd_of_dvd_pow h
  have h2 : D.ℓ ≤ i.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) h1
  have h3 : i.1 < nC D := i.2
  have h4 : nC D = (D.ℓ - 1) / 2 := rfl
  omega

/-- **`ord_p(q^{j²})` is never an integer at a bad place of the distinguished label** (`ℓ ∤ j²`
for `1 ≤ j ≤ ℓ* < ℓ`). -/
theorem not_exists_int_ordp_ind2Elt (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : IsBadK D (ind2Place D i p c)) :
    ¬ ∃ k : ℤ, ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) = k := by
  obtain ⟨w, hw, hvw⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField hbad
  exact not_exists_int_ordp_qroot_pow _ w hvw hw _ (not_dvd_ell_sq i)

/-- **Strict positivity of the (Ind2)-term at every bad place, at every prime** (tame or wild,
odd or `2`): `ind2Term > 0` whenever the place of the distinguished label lies over `V(F)^bad`.
This is the exact criterion `ind2Term = 0 ↔ ord_p(q^{j²}) = κ` together with `κ ∈ ℤ` and
`ord_p(q^{j²}) ∉ ℤ`; quantitatively `ind2Term ≥ {ord_p(q^{j²})}·log p`. -/
theorem ind2Term_pos_of_isBadK (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : IsBadK D (ind2Place D i p c)) : 0 < ind2Term D i p c := by
  rcases (ind2Term_nonneg D i p c).lt_or_eq with h | h
  · exact h
  · exact absurd (exists_int_ordp_of_ind2Term_eq_zero h.symm)
      (not_exists_int_ordp_ind2Elt i p c hbad)

/-- **Explicit positive lower bound at a bad place** (every prime): `ind2Term ≥ log p /
(2ℓ·[F : ℚ])`. Indeed `ord_p(q^{j²}) = j²·ord_w(q_w)/(2ℓ e_w)` has denominator dividing
`2ℓ e_w`, is not an integer, and `κ ≤ ⌊ord_p(q^{j²})⌋`. -/
theorem ind2Term_ge_of_isBadK (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : IsBadK D (ind2Place D i p c)) :
    Real.log p / (2 * D.ℓ * Module.finrank ℚ D.F) ≤ ind2Term D i p c := by
  obtain ⟨w, hw, hvw⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField hbad
  have hfr := fract_mul_log_le_ind2Term i p c
  set x := ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c) with hxdef
  set M : ℕ := 2 * D.ℓ * ramIdx D.F w with hMdef
  set N : ℕ := (i.1 + 1) ^ 2 * D.qOrder w hw with hNdef
  have hℓ0 : 0 < D.ℓ := D.prime.ℓ_prime.pos
  have hM0 : 0 < M := Nat.mul_pos (Nat.mul_pos two_pos hℓ0) (ramIdx_pos' w)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hx : x = (N : ℝ) / M := by
    rw [hxdef]
    unfold ind2Elt
    rw [ordp_pow', D.ordp_qroot _ w hvw hw]
    simp only [hNdef, hMdef]
    push_cast
    ring
  have hMx : (M : ℝ) * x = N := by rw [hx]; field_simp
  have hnotint : x ≠ ⌊x⌋ := by
    intro h
    exact not_exists_int_ordp_ind2Elt i p c hbad ⟨⌊x⌋, h⟩
  have hfp : 0 < Int.fract x := Int.fract_pos.mpr hnotint
  have hMf : (M : ℝ) * Int.fract x = ((N : ℤ) - (M : ℤ) * ⌊x⌋ : ℤ) := by
    rw [← Int.self_sub_floor, mul_sub, hMx]
    push_cast
    ring
  have hpos : (0 : ℤ) < (N : ℤ) - (M : ℤ) * ⌊x⌋ := by
    have : (0 : ℝ) < (((N : ℤ) - (M : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
      rw [← hMf]; exact mul_pos hMr hfp
    exact_mod_cast this
  have h1 : (1 : ℝ) ≤ (M : ℝ) * Int.fract x := by
    rw [hMf]; exact_mod_cast hpos
  have hfin : (ramIdx D.F w : ℝ) ≤ Module.finrank ℚ D.F := by
    exact_mod_cast ramIdx_le_finrank w
  have hlogp := log_prime_pos p
  have hF0 : (0 : ℝ) < Module.finrank ℚ D.F := by exact_mod_cast Module.finrank_pos
  calc Real.log p / (2 * D.ℓ * Module.finrank ℚ D.F) ≤ Real.log p / M := by
        refine div_le_div_of_nonneg_left hlogp.le hMr ?_
        simp only [hMdef]
        push_cast
        have : (0 : ℝ) < D.ℓ := by exact_mod_cast hℓ0
        nlinarith
    _ ≤ Int.fract x * Real.log p := by
        rw [div_le_iff₀ hMr]
        nlinarith
    _ ≤ ind2Term D i p c := hfr

/-- **The tame bad case**: for `p` odd and `e ≤ p − 2` at a bad place, exactly
`ind2Term = {ord_p(q^{j²})}·log p ∈ (0, log p)`. -/
theorem ind2Term_tame_bad (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : IsBadK D (ind2Place D i p c)) (hodd : Odd (p : ℕ))
    (htame : ramIdx D.Kt (ind2Place D i p c) ≤ (p : ℕ) - 2) :
    0 < Int.fract (ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)) * Real.log p ∧
      ind2Term D i p c =
        Int.fract (ordp D.Kt (ind2Place D i p c) (ind2Elt D i p c)) * Real.log p ∧
      ind2Term D i p c < Real.log p :=
  ⟨by rw [← ind2Term_eq_fract_of_tame i p c hodd htame]; exact ind2Term_pos_of_isBadK i p c hbad,
    ind2Term_eq_fract_of_tame i p c hodd htame, ind2Term_lt_log_of_tame i p c hodd htame⟩

/-- **The gap is strictly positive as soon as one (Ind2)-term is**: if
`ind2Term D i p c > 0` for some capsule `i`, prime `p` and tuple `c`, then `gap D > 0`
(the weight `∏_j [(F_mod)_{c j} : ℚ_p]/[F_mod : ℚ]` of `c` is positive and all terms of
`gap_eq` are nonnegative). -/
theorem gap_pos_of_ind2Term_pos (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hpos : 0 < ind2Term D i p c) : 0 < gap D := by
  rw [gap_eq]
  refine div_pos (Finset.sum_pos' (fun i' _ => finsum_nonneg fun vQ => gapHullAt_nonneg D i' vQ)
    ⟨i, Finset.mem_univ _, ?_⟩) (by exact_mod_cast nC_pos D)
  refine lt_of_lt_of_le ?_ (single_le_finsum (RationalPlace.finite p)
    (finite_support_gapHullAt D i) (gapHullAt_nonneg D i))
  change 0 < ∑ c' : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p),
    LocalTheory.tupleWeight (.finite p) c' * ind2Term D i p c'
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun c' =>
    LocalTheory.tupleWeight (.finite p) c' * ind2Term D i p c') (fun c' _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => (LocalTheory.weight_pos _ _ _).le) (ind2Term_nonneg D i p c'))
    (Finset.mem_univ c))
  exact mul_pos (Finset.prod_pos fun _ _ => LocalTheory.weight_pos _ _ _) hpos

/-- **Genuine `InitialThetaData` strictness**: `gap D > 0` as soon as the place of the
distinguished label of some tuple lies over `V(F)^bad`, at any prime. -/
theorem gap_pos_of_isBadK (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (hbad : IsBadK D (ind2Place D i p c)) : 0 < gap D :=
  gap_pos_of_ind2Term_pos i p c (ind2Term_pos_of_isBadK i p c hbad)

/-- **`gap D > 0` for every initial Θ-datum with a bad place `u ∈ V_mod^bad`** (the valuation
section lies over `u`): the (Var)-wall is strictly weaker than the Scholze–Stix wall
(with hull). -/
theorem gap_pos_of_mem_VBad (u : FinitePlace D.Fmod) (hu : u ∈ D.VBad) : 0 < gap D := by
  let p : Nat.Primes := ⟨residueChar u, residueChar_prime u⟩
  let c : InitialThetaData.Lab (nC D) ⟨0, nC_pos D⟩ → LocalTheory.Fiber D.Fmod (.finite p) :=
    fun _ => ⟨Place.finite u, rfl⟩
  refine gap_pos_of_isBadK ⟨0, nC_pos D⟩ p c ?_
  exact ⟨u, hu, D.V.sectFin_liesOver u⟩

/-- **`gap D > 0` for every genuine initial Θ-datum**: `D.VBad` is nonempty by IUT I,
Definition 3.1(b) (`D.global.bad_nonempty`). -/
theorem gap_pos : 0 < gap D :=
  let ⟨u, hu⟩ := D.global.bad_nonempty
  gap_pos_of_mem_VBad u hu

/-- **Uniform bound on the (Ind2)-terms**, independent of the sizes `ord_w(q_w)`:
`ind2Term ≤ log p + 3 + log [K : ℚ]` (`e ≤ [K : ℚ]`, `ind2Term_lt_log_add`). -/
theorem ind2Term_le_bound (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c ≤ Real.log p + 3 + Real.log (Module.finrank ℚ D.Kt) := by
  have h := ind2Term_lt_log_add i p c
  have hfin : 1 ≤ Module.finrank ℚ D.Kt := Module.finrank_pos
  have hlog : 0 ≤ Real.log (Module.finrank ℚ D.Kt) :=
    Real.log_nonneg (by exact_mod_cast hfin)
  have he := ramIdx_le_finrank (ind2Place D i p c)
  have he1 : 0 < ramIdx D.Kt (ind2Place D i p c) := ramIdx_pos' _
  split_ifs at h
  · have : Real.log (ramIdx D.Kt (ind2Place D i p c)) ≤ Real.log (Module.finrank ℚ D.Kt) :=
      Real.log_le_log (by exact_mod_cast he1) (by exact_mod_cast he)
    linarith
  · linarith

/-- **Local bound ⇒ bound on the gap**: if `ind2Term ≤ B p` at every bad residue
characteristic, then `gap D ≤ ∑_{p ∈ badChars} B p`. -/
theorem gap_le_sum_of_bound (B : ℕ → ℝ)
    (hB : ∀ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
      (p : ℕ) ∈ D.badChars → ind2Term D i p c ≤ B p) :
    gap D ≤ ∑ q ∈ D.badChars, B q := by
  classical
  let φ : ℕ → RationalPlace := fun q => if h : q.Prime then .finite ⟨q, h⟩ else .infinite
  have hφ : ∀ q ∈ D.badChars, ∀ h : q.Prime, φ q = .finite ⟨q, h⟩ := fun q _ h => dif_pos h
  have hi : ∀ i : Fin (nC D), ∑ᶠ vQ, gapHullAt D i vQ ≤ ∑ q ∈ D.badChars, B q := by
    intro i
    have hsupp : Function.support (gapHullAt D i) ⊆ ↑(D.badChars.image φ) := by
      intro vQ hvQ
      rcases vQ with p | _
      · by_cases hb : (p : ℕ) ∈ D.badChars
        · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hb, ?_⟩)
          rw [hφ p hb p.2]
          rfl
        · exact absurd (gapHullAt_eq_zero D i p hb) hvQ
      · exact absurd rfl hvQ
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine (Finset.sum_image_le_of_nonneg fun u _ => gapHullAt_nonneg D i u).trans
      (Finset.sum_le_sum fun q hq => ?_)
    have hqp := InitialThetaData.badChars_prime D q hq
    rw [hφ q hq hqp]
    change ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite ⟨q, hqp⟩),
      LocalTheory.tupleWeight (.finite ⟨q, hqp⟩) c * ind2Term D i ⟨q, hqp⟩ c ≤ B q
    calc _ ≤ ∑ c : InitialThetaData.Lab (nC D) i →
          LocalTheory.Fiber D.Fmod (.finite ⟨q, hqp⟩),
          LocalTheory.tupleWeight (.finite ⟨q, hqp⟩) c * B q :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hB i ⟨q, hqp⟩ c hq)
          (Finset.prod_nonneg fun _ _ => (LocalTheory.weight_pos _ _ _).le)
      _ = B q := by
        rw [← Finset.sum_mul, LocalTheory.sum_tupleWeight D.placeSect (nC D) i
          (.finite ⟨q, hqp⟩), one_mul]
  rw [gap_eq]
  have hn : (0 : ℝ) < nC D := by exact_mod_cast nC_pos D
  rw [div_le_iff₀ hn]
  calc ∑ i : Fin (nC D), ∑ᶠ vQ, gapHullAt D i vQ ≤ ∑ _i : Fin (nC D), ∑ q ∈ D.badChars, B q :=
        Finset.sum_le_sum fun i _ => hi i
    _ = (∑ q ∈ D.badChars, B q) * nC D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Explicit upper bound for the gap, independent of the sizes `ord_w(q_w)`**:
`Δ(D) ≤ ∑_{p ∈ badChars} (log p + 3 + log [K : ℚ])`. -/
theorem gap_le_sum_log_add : gap D ≤
    ∑ q ∈ D.badChars, (Real.log q + 3 + Real.log (Module.finrank ℚ D.Kt)) :=
  gap_le_sum_of_bound _ fun i p c _ => ind2Term_le_bound i p c

/-- **The tame bound**: if every bad residue characteristic is a tame prime (`IsTamePrime`: odd,
all `e_w ≤ p − 2` for `w ∣ p`), then `Δ(D) ≤ ∑_{p ∈ badChars} log p`. -/
theorem gap_le_sum_log_of_tame
    (h : ∀ p : Nat.Primes, (p : ℕ) ∈ D.badChars → IsTamePrime D p) :
    gap D ≤ ∑ q ∈ D.badChars, Real.log q :=
  gap_le_sum_of_bound _ fun i p c hp =>
    (ind2Term_lt_log_of_tame i p c (h p hp).1 ((h p hp).2 _ (residueChar_ind2Place i p c))).le

/-- **Exact vanishing criterion, lattice form**: `ind2Term = 0` iff
`q_v^{j²}·𝓘_v = p^κ·𝓘_v` as sets (`𝓘_v` the log-shell of the completion at the place of the
distinguished label; equivalently in `factorLogShell`, `smul_factorLogShell_eq_iff`). -/
theorem ind2Term_eq_zero_iff_smul_logShell_eq (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2Term D i p c = 0 ↔
      ind2Elt D i p c • Iut.logShell (completionAt D.Kt (ind2Place D i p c)) p =
        (((p : ℕ) : completionAt D.Kt (ind2Place D i p c)) ^ ind2Exp D i p c) •
          Iut.logShell (completionAt D.Kt (ind2Place D i p c)) p := by
  rw [ind2Term_eq_zero_iff, ind2Exp, LocalConstruct.ordp_eq_logShellExp_iff (ind2Elt_ne_zero i p c)]
  rw [residueChar_ind2Place]

end

end WallEquiv

end Iut
