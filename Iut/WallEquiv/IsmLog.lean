/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.IsmNorm
import Iut.Reconstruction.Local.LogShellGalois

/-!
# `Ism(G_K)` stabilizes the open subgroups of the log-shell `𝓘_K ⊆ \bar{ℚ}_p`

Problem 8 (c) of `OPEN_PROBLEMS.md`, second half, steps 1 and 2 of the four listed in the module
docstring of `Iut/WallEquiv/IsmNorm.lean`. Nothing here proves `Wall`, `SSIneq`,
`Cor312VariantHolds` or ABC.

The repository has two models of `Ism`: `Multiradial.PrimeStrip.Ism p K` (open subgroups of
`G_K`, `Kummer.lean`) and `Reconstruction.Ism p Ω k` (finite subextensions,
`Iut/Reconstruction/Local/LogShellGalois.lean`, which also has `log_k : k∼ ≃ Ω`, `logEquivMu`).
For `Ω = \bar{ℚ}_p` the two quotients `O^{×μ}` are the same type (`unitsOneBar_eq`, by `rfl`:
the norm of `PadicAlgCl p` is the spectral norm).

* **Step 1, `toRec_mem_Ism`**: `Multiradial.PrimeStrip.Ism p K ⊆ Reconstruction.Ism p \bar{ℚ}_p K`
  (`galMu_eq_smul`, `mem_lattice_iff`). So upstream's `ismLogEquiv` (the additive automorphism of
  `\bar{ℚ}_p` induced through `log`) and its theorems (`ismLogEquiv_logShell`,
  `ismLogEquiv_comm`, `ismLogEquiv_mem`) apply to every `ι ∈ Ism p K`.
* **Step 2, `ismLogEquiv_mem_of_le`**: for `K` finite over `ℚ_p`, `ι ∈ Ism p K`, and an
  additive subgroup `N` with `p^n·𝓘_K ⊆ N ⊆ 𝓘_K`, `ismLogEquiv ι` maps `N` into `N`. Here
  `𝓘_K = shell K = (p*)⁻¹·log(O_K^{×μ})`, which is the IUT log-shell `Iut.logShell K p`
  (`coe_shell`, from upstream `image_logShellTilde`). The proof pulls `N` back to the subgroup
  `latticeOf K N` of `latticeH p K ⊤`; it contains the `p^n`-th powers, which have finite index
  by local class field theory (`index_powRange_ne_zero`), so
  `IsmNorm.mem_of_mem_of_relIndex_ne_zero` applies.
* For initial Θ-data, `coe_shell_Lv` identifies `shell L_v` with `ι(𝓘_{K_v})` for the log-shell
  `Iut.logShell (Kv D v) (pv D v)` of the completion, the one `LocalConstruct.factorLogShell`
  uses (upstream `image_logShellTilde_algHom`), and `IsmV.ismLogEquiv_mem_of_le` states step 2
  for `IsmV D v`.

## Labels

`Ism`, `latticeH`, `logEquivMu`, `ismLogEquiv`, `Iut.logShell` are the upstream definitions,
including their documented model choices (`Ism` without continuity, so the statements hold
a fortiori for IUT's `Ism(G)`; `O^{×μ}` as a quotient by the torsion). The open subgroups are
taken between `p^n·𝓘_K` and `𝓘_K`, as in `Ind2Fidelity.OpenStable`.

## What is not done

* Step 3, the `ℚ_p`-linearity of `ismLogEquiv ι` on `K`, is done in
  `Iut/WallEquiv/IsmLinear.lean` (`IsmLinear.ismLogEquiv_smul`): step 2 applied to
  `N = p^n·𝓘_K` gives continuity on `K`, and a continuous additive map is `ℚ_p`-linear
  (`PadicSmul.map_smul_of_continuous_padic`).
* Step 4 (stated as `IsmStatements.IsmFactorStatement`): the factor automorphism
  `g_ι : Factor ≃ₗ[ℚ_p] Factor` through `K_v ≃ L_v` (`eL`) and `factorMk`, and
  `g_ι ∈ factorAut ∧ OpenStable`.
-/

noncomputable section

namespace Iut

namespace WallEquiv

namespace IsmLog

open Multiradial.PrimeStrip Frobenioid IsmNorm

variable {p : ℕ} [Fact p.Prime]

/-! ### The two models of `O^{×μ}_{\bar{ℚ}_p}` and of `Ism` -/

/-- `O^×_{\bar{ℚ}_p}` of `Kummer.lean` is `𝒪^×_Ω` of `LogShellGalois.lean` for
`Ω = \bar{ℚ}_p`; hence `OxMuBar p` is `Reconstruction.unitsMu p \bar{ℚ}_p`. -/
lemma unitsOneBar_eq : unitsOneBar p = Reconstruction.unitsΩ p (PadicAlgCl p) := rfl

/-- `ι : O^{×μ}_{\bar{ℚ}_p} ≃* O^{×μ}_{\bar{ℚ}_p}` read in the model of `LogShellGalois.lean`. -/
abbrev toRec (ι : OxMuBar p ≃* OxMuBar p) :
    Reconstruction.unitsMu p (PadicAlgCl p) ≃* Reconstruction.unitsMu p (PadicAlgCl p) := ι

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- The Galois actions of the two models agree. -/
lemma galMu_eq_smul (σ : PAdicGalois.GK p K) (x : OxMuBar p) :
    Reconstruction.galMu σ x = σ • x := by
  induction x using QuotientGroup.induction_on with
  | H u => rfl

/-- The lattice of a subextension `E/K` in `LogShellGalois.lean` is `latticeH p K G_E`. -/
lemma mem_lattice_iff (E : IntermediateField K (PadicAlgCl p)) (a : OxMuBar p) :
    a ∈ Reconstruction.lattice p (E.restrictScalars ℚ_[p]) ↔
      a ∈ latticeH p K E.fixingSubgroup := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, fun σ hσ => Subtype.ext (Units.ext
      ((IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ _ hu)), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, ?_, rfl⟩
    have h : ((u : unitsOneBar p) : (PadicAlgCl p)ˣ).val ∈
        IntermediateField.fixedField E.fixingSubgroup :=
      (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ => val_actU_eq (hu σ hσ)
    rw [InfiniteGalois.fixedField_fixingSubgroup] at h
    exact h

/-- The lattice of `K` itself is `latticeH p K ⊤`. -/
lemma mem_lattice_self_iff (a : OxMuBar p) :
    a ∈ Reconstruction.lattice p K ↔ a ∈ latticeH p K ⊤ := by
  have h := mem_lattice_iff (K := K) ⊥ a
  rwa [IntermediateField.restrictScalars_bot_eq_self, IntermediateField.fixingSubgroup_bot] at h

/-- **Step 1: `Multiradial.PrimeStrip.Ism p K ⊆ Reconstruction.Ism p \bar{ℚ}_p K`.** -/
theorem toRec_mem_Ism {ι : OxMuBar p ≃* OxMuBar p} (hι : ι ∈ Ism p K) :
    toRec ι ∈ Reconstruction.Ism p (PadicAlgCl p) K := by
  refine ⟨fun σ a => ?_, fun E hE a => ?_⟩
  · change ι (Reconstruction.galMu σ a) = Reconstruction.galMu σ (ι a)
    rw [galMu_eq_smul, galMu_eq_smul]
    exact hι.1 σ a
  · haveI := hE
    exact (mem_lattice_iff E a).trans
      ((hι.2 _ (IntermediateField.fixingSubgroup_isOpen E) a).trans (mem_lattice_iff E (ι a)).symm)

/-! ### `(p*)⁻¹·log` and the log-shell -/

/-- `a ↦ (p*)⁻¹·log a` on `O^{×μ}_{\bar{ℚ}_p}`, through upstream `logEquivMu`. -/
def ell : Additive (OxMuBar p) →+ PadicAlgCl p :=
  (Reconstruction.logEquivMu p (PadicAlgCl p)).toAddMonoidHom.comp
    (TensorProduct.mk ℤ ℚ (Additive (Reconstruction.unitsMu p (PadicAlgCl p)))
      ((Reconstruction.pStar p : ℚ)⁻¹)).toAddMonoidHom

lemma ell_apply (a : OxMuBar p) : ell (Additive.ofMul a) =
    Reconstruction.logEquivMu p (PadicAlgCl p)
      (((Reconstruction.pStar p : ℚ)⁻¹) ⊗ₜ Additive.ofMul a) := rfl

/-- `ismLogEquiv ι (ell a) = ell (ι a)`. -/
lemma ismLogEquiv_ell (ι : OxMuBar p ≃* OxMuBar p) (a : OxMuBar p) :
    Reconstruction.ismLogEquiv (toRec ι) (ell (Additive.ofMul a)) =
      ell (Additive.ofMul (ι a)) := by
  rw [ell_apply, Reconstruction.ismLogEquiv_logEquivMu]
  rfl

variable (K) in
/-- **The log-shell `𝓘_K = (p*)⁻¹·log(O_K^{×μ})`** as an additive subgroup of `\bar{ℚ}_p`. -/
def shell : AddSubgroup (PadicAlgCl p) := (latticeH p K ⊤).toAddSubgroup.map ell

lemma mem_shell {y : PadicAlgCl p} :
    y ∈ shell K ↔ ∃ a ∈ latticeH p K ⊤, ell (Additive.ofMul a) = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.toMul, hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Additive.ofMul a, ha, rfl⟩

lemma coe_shell_eq_image :
    (shell K : Set (PadicAlgCl p)) =
      Reconstruction.logEquivMu p (PadicAlgCl p) '' Reconstruction.logShellTilde p K := by
  ext y
  simp only [SetLike.mem_coe, mem_shell, Set.mem_image, Reconstruction.logShellTilde,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, (mem_lattice_self_iff a).2 ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, (mem_lattice_self_iff a).1 ha, rfl⟩

open scoped Reconstruction.PadicSub in
/-- **`shell K` is the IUT log-shell `Iut.logShell K p`** (for the canonical valuation of `K`,
upstream `image_logShellTilde`). -/
theorem coe_shell [FiniteDimensional ℚ_[p] K] :
    (shell K : Set (PadicAlgCl p)) = (fun y : K => (y : PadicAlgCl p)) '' logShell K p := by
  rw [coe_shell_eq_image, Reconstruction.image_logShellTilde]

/-! ### Open subgroups of the log-shell -/

variable (K) in
/-- The subgroup `{a ∈ latticeH p K ⊤ | ell a ∈ N}` of `O^{×μ}_{\bar{ℚ}_p}`. -/
def latticeOf (N : AddSubgroup (PadicAlgCl p)) : Subgroup (OxMuBar p) where
  carrier := {a | a ∈ latticeH p K ⊤ ∧ ell (Additive.ofMul a) ∈ N}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [ofMul_mul, map_add]
    exact N.add_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by
    rw [ofMul_one, map_zero]
    exact N.zero_mem⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    rw [ofMul_inv, map_neg]
    exact N.neg_mem ha.2⟩

variable [FiniteDimensional ℚ_[p] K]

/-- The `m`-th powers have finite index in the units of norm one of `K` (`m ≠ 0`): local class
field theory gives it in `Kˣ` (`index_sup_powRange_ne_zero`), and an `m`-th root of a unit of
norm one has norm one. -/
lemma index_powRange_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (powMonoidHom m : unitsOne p K →* unitsOne p K).range.index ≠ 0 := by
  have h0 := index_sup_powRange_ne_zero (p := p) (K := K) ⊥ hm
  rw [bot_sup_eq] at h0
  have h1 : (((powMonoidHom m : Kˣ →* Kˣ).range).comap (unitsOne p K).subtype).index ≠ 0 := by
    rw [Subgroup.index_comap, Subgroup.range_subtype]
    exact ne_zero_of_dvd_ne_zero h0 (Subgroup.relIndex_dvd_index_of_normal _ _)
  refine ne_zero_of_dvd_ne_zero h1 (Subgroup.index_dvd_of_le ?_)
  rintro x ⟨w, hw⟩
  have hxw : ((x : unitsOne p K) : Kˣ) = w ^ m := hw.symm
  have hwU : w ∈ unitsOne p K := by
    have hx : ‖algebraMap K (PadicAlgCl p) (((x : unitsOne p K) : Kˣ) : K)‖ = 1 := x.2
    rw [hxw, Units.val_pow_eq_pow_val, map_pow, norm_pow] at hx
    rw [mem_unitsOne]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 hx
  exact ⟨⟨w, hwU⟩, Subtype.ext hw⟩

/-- **Step 2: `ismLogEquiv ι` stabilizes every additive subgroup `N` with
`p^n·𝓘_K ⊆ N ⊆ 𝓘_K`**, for `ι ∈ Ism p K` and `K` finite over `ℚ_p`. -/
theorem ismLogEquiv_mem_of_le {ι : OxMuBar p ≃* OxMuBar p} (hι : ι ∈ Ism p K)
    {N : AddSubgroup (PadicAlgCl p)} {n : ℕ}
    (hlow : ∀ y ∈ shell K, (p : PadicAlgCl p) ^ n * y ∈ N) (hup : N ≤ shell K)
    {y : PadicAlgCl p} (hy : y ∈ N) : Reconstruction.ismLogEquiv (toRec ι) y ∈ N := by
  have hVle : latticeOf K N ≤ latticeH p K ⊤ := fun a ha => ha.1
  have hV : (latticeOf K N).relIndex (latticeH p K ⊤) ≠ 0 := by
    rw [← index_comap_toOxMu]
    refine ne_zero_of_dvd_ne_zero (index_powRange_ne_zero (K := K) (m := p ^ n)
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) (Subgroup.index_dvd_of_le ?_)
    rintro _ ⟨w, rfl⟩
    rw [Subgroup.mem_comap]
    refine ⟨(latticeH_top_eq_range K).ge ⟨_, rfl⟩, ?_⟩
    rw [powMonoidHom_apply, map_pow, ofMul_pow, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
    exact hlow _ (mem_shell.2 ⟨_, (latticeH_top_eq_range K).ge ⟨w, rfl⟩, rfl⟩)
  obtain ⟨a, ha, rfl⟩ := mem_shell.1 (hup hy)
  rw [ismLogEquiv_ell]
  exact (IsmNorm.mem_of_mem_of_relIndex_ne_zero hι hVle hV ⟨ha, hy⟩).2

/-! ### The local data of initial Θ-data -/

section Theta

variable (D : InitialThetaData.{0}) (v : Vnon D)

/-- **`shell L_v = ι(𝓘_{K_v})`**, for the log-shell `Iut.logShell (Kv D v) (pv D v)` of the
completion (the one `LocalConstruct.factorLogShell` uses; upstream
`image_logShellTilde_algHom`). -/
theorem coe_shell_Lv :
    letI := padicAlg D v
    haveI := isAlgebraic_padicAlg D v
    (shell (Lv D v) : Set (PadicAlgCl (pv D v))) =
      iota (pv D v) (Kv D v) '' logShell (Kv D v) (pv D v) := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  rw [coe_shell_eq_image]
  exact Reconstruction.image_logShellTilde_algHom (iota (pv D v) (Kv D v))

/-- Step 1 for `IsmV D v`. -/
theorem IsmV.toRec_mem_Ism {ι : OxMuBar (pv D v) ≃* OxMuBar (pv D v)} (hι : ι ∈ IsmV D v) :
    toRec ι ∈ Reconstruction.Ism (pv D v) (PadicAlgCl (pv D v)) (Lv D v) :=
  IsmLog.toRec_mem_Ism hι

/-- Step 2 for `IsmV D v`: `ismLogEquiv ι` stabilizes every additive subgroup between
`p^n·ι(𝓘_{K_v})` and `ι(𝓘_{K_v})` (`coe_shell_Lv`). -/
theorem IsmV.ismLogEquiv_mem_of_le {ι : OxMuBar (pv D v) ≃* OxMuBar (pv D v)}
    (hι : ι ∈ IsmV D v) {N : AddSubgroup (PadicAlgCl (pv D v))} {n : ℕ}
    (hlow : ∀ y ∈ shell (Lv D v), ((pv D v : ℕ) : PadicAlgCl (pv D v)) ^ n * y ∈ N)
    (hup : N ≤ shell (Lv D v)) {y : PadicAlgCl (pv D v)} (hy : y ∈ N) :
    Reconstruction.ismLogEquiv (toRec ι) y ∈ N := by
  haveI := IsmNorm.finiteDimensional_Lv D v
  exact IsmLog.ismLogEquiv_mem_of_le hι hlow hup hy

end Theta

end IsmLog

end WallEquiv

end Iut
