/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.Multiradial.PrimeStrip.Kummer
import LocalClassFieldTheory.Reciprocity.ExistenceTheorem

/-!
# `Ism(G_K)` preserves every subgroup of finite index of `O_K^{×μ}`

Problem 8 (c) of `OPEN_PROBLEMS.md`, first half. Nothing here proves `Wall`, `SSIneq`,
`Cor312VariantHolds` or ABC.

Let `K ⊆ \bar{ℚ}_p` be finite over `ℚ_p` and `ι ∈ Ism p K` (`Multiradial.PrimeStrip.Ism`: a
`G_K`-equivariant automorphism of `O^{×μ}_{\bar{ℚ}_p}` preserving `latticeH p K H` for every
open subgroup `H ⊆ G_K`). **`map_eq_of_relIndex_ne_zero`**: `ι` maps every subgroup
`V ≤ latticeH p K ⊤` of finite index onto itself. `IsmV.map_eq_of_relIndex_ne_zero` states it
for the local data `L_v = ι(K_v)` of initial Θ-data.

## Proof

* `latticeH p K ⊤` is the image of the units of norm one of `K` (`latticeH_top_eq_range`), and
  for a finite `L/K` inside `\bar{ℚ}_p`, `latticeH p K G_L` is the image of those of `L`
  (`latticeH_fixingSubgroup_eq_range`); both use `InfiniteGalois.fixedField_fixingSubgroup`.
* `normQ L x = ∏_τ σ_τ • x`, the product over the `K`-embeddings `τ : L → \bar{ℚ}_p` of chosen
  lifts `σ_τ ∈ G_K` (`liftAut`). It commutes with every `G_K`-equivariant endomorphism
  (`map_normQ`), and on the image of the units of norm one of `L` it is the field norm
  `N_{L/K}` (`normQ_toOxMu`, from `Algebra.norm_eq_prod_embeddings`).
* With `V'` the preimage of `V` in `O_K^×` and `m` its index, `N = V' ⊔ (Kˣ)^m` contains the
  norm group of a finite abelian extension (`PadicField.exists_abFin_normGroup_le_pow'`), so it
  has finite index, and by the local existence theorem (`PadicField.existence`,
  `lana-agents/local-class-field-theory`) `N = N_{L/K} Lˣ` for a finite abelian `L/K`. Units of
  norm one in `N` lie in `V'` (`mem_of_mem_sup_powRange`), and since
  `‖N_{L/K} y‖ = ‖y‖^{[L:K]}` (`norm_algebraMap_norm`) they are the norms of units of norm one
  of `L`. Hence `V` is the image under `normQ L` of `latticeH p K G_L`; `ι` preserves
  `latticeH p K G_L` (`G_L` is open, `IntermediateField.fixingSubgroup_isOpen`) and commutes
  with `normQ L`, so `ι V ⊆ V` (`mem_of_mem_of_relIndex_ne_zero`), and the same for `ι⁻¹`.

This is the class-field-theoretic step stated (on paper) in the module docstring of
`Iut/WallEquiv/Ind2Fidelity.lean`, now checked on the upstream definitions of `Ism` and
`latticeH`. It uses the existence theorem of `lana-agents/local-class-field-theory` as proved
there; no hypothesis is added.

## What is not done

The second half of Problem 8 (c): transport along `log` to `Ind2Fidelity.OpenStable` on
`LocalConstruct.Factor`. Upstream `Iut/Reconstruction/Local/LogShellGalois.lean` already has the
logarithm `𝒪^{×μ}_Ω → Ω` with torsion kernel and its own `Reconstruction.Ism` (lattices of
finite subextensions instead of open subgroups) with `ismLogEquiv_logShell`. Four steps:
identifying the two definitions of `Ism`, turning `map_eq_of_relIndex_ne_zero` into stability of
the open subgroups of the log-shell (both in `Iut/WallEquiv/IsmLog.lean`), the `ℚ_p`-linearity
of the transported map, and the comparison `K_v ≃ L_v` with `Factor` (both still missing).
`Ism` here carries no continuity condition (upstream's documented deviation), so the statements
hold a fortiori for IUT's `Ism(G)`.
-/

noncomputable section

namespace Iut

namespace WallEquiv

namespace IsmNorm

open Multiradial.PrimeStrip Frobenioid

variable {p : ℕ} [Fact p.Prime]

/-! ### Units of norm one of a field over `\bar{ℚ}_p` -/

section UnitsOne

variable (p) (F : Type*) [Field F] [Algebra F (PadicAlgCl p)]

/-- The units of `F` whose image in `\bar{ℚ}_p` has norm one (`O_F^×` for `F ⊆ \bar{ℚ}_p`). -/
def unitsOne : Subgroup Fˣ where
  carrier := {x | ‖algebraMap F (PadicAlgCl p) (x : F)‖ = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul, map_mul, norm_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at ha ⊢
    rw [ha, inv_one]

lemma mem_unitsOne {x : Fˣ} :
    x ∈ unitsOne p F ↔ ‖algebraMap F (PadicAlgCl p) (x : F)‖ = 1 := Iff.rfl

/-- `O_F^× → O^×_{\bar{ℚ}_p}`. -/
def toUnitsOneBar : unitsOne p F →* unitsOneBar p where
  toFun x := ⟨Units.map (algebraMap F (PadicAlgCl p) : F →* PadicAlgCl p) x, x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma toUnitsOneBar_val (x : unitsOne p F) :
    (((toUnitsOneBar p F x : unitsOneBar p) : (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      algebraMap F (PadicAlgCl p) ((x : Fˣ) : F) := rfl

/-- `O_F^× → O^{×μ}_{\bar{ℚ}_p}`. -/
def toOxMu : unitsOne p F →* OxMuBar p :=
  (QuotientGroup.mk' _).comp (toUnitsOneBar p F)

lemma toOxMu_apply (x : unitsOne p F) :
    toOxMu p F x = QuotientGroup.mk (toUnitsOneBar p F x) := rfl

end UnitsOne

/-! ### The lattices `latticeH` as images of units of norm one -/

section Lattice

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- The value in `\bar{ℚ}_p` of an element of `O^×_{\bar{ℚ}_p}`. -/
local notation "val" u => (((u : unitsOneBar p) : (PadicAlgCl p)ˣ) : PadicAlgCl p)

lemma val_actU_eq {σ : PAdicGalois.GK p K} {u : unitsOneBar p} (h : actU p K σ u = u) :
    σ (val u) = val u :=
  congrArg (fun z : unitsOneBar p => (((z : unitsOneBar p) : (PadicAlgCl p)ˣ) : PadicAlgCl p)) h

variable (K) in
/-- **`latticeH p K ⊤` is the image of `O_K^×`** (`G_K` fixes exactly `K`). -/
theorem latticeH_top_eq_range : latticeH p K ⊤ = (toOxMu p K).range := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (val u)).2 fun σ =>
      val_actU_eq (hu σ trivial)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (by rw [← hk, map_zero])
    refine ⟨⟨Units.mk0 k hk0, ?_⟩, ?_⟩
    · change ‖algebraMap K (PadicAlgCl p) k‖ = 1
      rw [hk]
      exact u.2
    · exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext hk))
  · rintro _ ⟨x, rfl⟩
    exact ⟨toUnitsOneBar p K x, fun σ _ => Subtype.ext (Units.ext (σ.commutes _)), rfl⟩

variable (L : IntermediateField K (PadicAlgCl p))

/-- **`latticeH p K G_L` is the image of `O_L^×`** for every subextension `L/K` (`G_L` is the
fixing subgroup of `L`, whose fixed field is `L`). -/
theorem latticeH_fixingSubgroup_eq_range :
    latticeH p K L.fixingSubgroup = (toOxMu p L).range := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hmem : (val u) ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact fun σ hσ => val_actU_eq (hu σ hσ)
    have hne : ((⟨val u, hmem⟩ : L)) ≠ 0 := fun h =>
      Units.ne_zero ((u : unitsOneBar p) : (PadicAlgCl p)ˣ) (congrArg Subtype.val h)
    exact ⟨⟨Units.mk0 _ hne, u.2⟩, congrArg QuotientGroup.mk (Subtype.ext (Units.ext rfl))⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨toUnitsOneBar p L y, fun σ hσ => Subtype.ext (Units.ext
      ((IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ _ ((y : Lˣ) : L).2)), rfl⟩

end Lattice

/-! ### The norm map on `O^{×μ}` -/

section Norm

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (L : IntermediateField K (PadicAlgCl p))

/-- A lift `σ_τ ∈ G_K` of a `K`-embedding `τ : L → \bar{ℚ}_p`. -/
def liftAut (τ : L →ₐ[K] PadicAlgCl p) : PAdicGalois.GK p K :=
  AlgEquiv.ofBijective (τ.liftNormal (PadicAlgCl p)) (Algebra.IsAlgebraic.algHom_bijective _)

lemma liftAut_apply (τ : L →ₐ[K] PadicAlgCl p) (y : L) :
    liftAut L τ (y : PadicAlgCl p) = τ y :=
  τ.liftNormal_commutes (PadicAlgCl p) y

variable [FiniteDimensional K L]

/-- **The norm map of `L/K` on `O^{×μ}_{\bar{ℚ}_p}`**: `x ↦ ∏_τ σ_τ • x` over the
`K`-embeddings `τ` of `L`. -/
def normQ (x : OxMuBar p) : OxMuBar p := ∏ τ : L →ₐ[K] PadicAlgCl p, liftAut L τ • x

/-- **`normQ` commutes with every `G_K`-equivariant endomorphism.** -/
lemma map_normQ {F : Type*} [FunLike F (OxMuBar p) (OxMuBar p)]
    [MonoidHomClass F (OxMuBar p) (OxMuBar p)] (f : F)
    (hf : ∀ (σ : PAdicGalois.GK p K) x, f (σ • x) = σ • f x) (x : OxMuBar p) :
    f (normQ L x) = normQ L (f x) := by
  simp only [normQ, map_prod, hf]

/-- `N_{L/K}(y) = ∏_τ σ_τ(y)` in `\bar{ℚ}_p`. -/
lemma algebraMap_norm_eq_prod (y : L) :
    algebraMap K (PadicAlgCl p) (Algebra.norm K y) =
      ∏ τ : L →ₐ[K] PadicAlgCl p, liftAut L τ (y : PadicAlgCl p) := by
  rw [Algebra.norm_eq_prod_embeddings]
  simp only [liftAut_apply]

/-- **`‖N_{L/K}(y)‖ = ‖y‖^{[L:K]}`** (the norm of `\bar{ℚ}_p` is `G_K`-invariant). -/
lemma norm_algebraMap_norm (y : L) :
    ‖algebraMap K (PadicAlgCl p) (Algebra.norm K y)‖ =
      ‖(y : PadicAlgCl p)‖ ^ Fintype.card (L →ₐ[K] PadicAlgCl p) := by
  rw [algebraMap_norm_eq_prod, norm_prod]
  simp only [PAdicGalois.norm_smul, Finset.prod_const, Finset.card_univ]

/-- A unit of `L` whose norm to `K` has norm one has norm one. -/
lemma norm_eq_one_of_norm_norm (y : L)
    (hy : ‖algebraMap K (PadicAlgCl p) (Algebra.norm K y)‖ = 1) : ‖(y : PadicAlgCl p)‖ = 1 := by
  haveI : Nonempty (L →ₐ[K] PadicAlgCl p) := ⟨L.val⟩
  rw [norm_algebraMap_norm] at hy
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 hy

/-- **The field norm `N_{L/K} : O_L^× → O_K^×`.** -/
def normUnits : unitsOne p L →* unitsOne p K where
  toFun y := ⟨Units.map (Algebra.norm K : L →* K) y, by
    change ‖algebraMap K (PadicAlgCl p) (Algebra.norm K ((y : Lˣ) : L))‖ = 1
    rw [norm_algebraMap_norm, show ‖(((y : Lˣ) : L) : PadicAlgCl p)‖ = 1 from y.2, one_pow]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma normUnits_val (y : unitsOne p L) :
    (((normUnits L y : unitsOne p K) : Kˣ) : K) = Algebra.norm K ((y : Lˣ) : L) := rfl

/-- **On `O_L^×`, `normQ` is the field norm**: `normQ L (y mod μ) = N_{L/K}(y) mod μ`. -/
theorem normQ_toOxMu (y : unitsOne p L) :
    normQ L (toOxMu p L y) = toOxMu p K (normUnits L y) := by
  simp only [normQ, toOxMu_apply, smul_mk]
  rw [← QuotientGroup.mk_prod]
  refine congrArg QuotientGroup.mk (Subtype.ext (Units.ext ?_))
  rw [toUnitsOneBar_val, normUnits_val, algebraMap_norm_eq_prod]
  simp only [SubmonoidClass.coe_finsetProd, Units.coe_prod, actU_val, toUnitsOneBar_val]
  rfl

end Norm

/-! ### The main theorem -/

section Main

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- Units of norm one in `V' ⊔ (Kˣ)^m` lie in `V'`, if `V'` is the image of a subgroup of index
`m` of the units of norm one. -/
lemma mem_of_mem_sup_powRange (V₀ : Subgroup (unitsOne p K)) (hidx : V₀.index ≠ 0) {k : Kˣ}
    (hk : k ∈ V₀.map (unitsOne p K).subtype ⊔ (powMonoidHom V₀.index : Kˣ →* Kˣ).range)
    (hkU : k ∈ unitsOne p K) : k ∈ V₀.map (unitsOne p K).subtype := by
  obtain ⟨v, ⟨v₀, hv₀, rfl⟩, z, ⟨w, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hk
  have hv : ‖algebraMap K (PadicAlgCl p) (((v₀ : unitsOne p K) : Kˣ) : K)‖ = 1 := v₀.2
  have hwU : w ∈ unitsOne p K := by
    rw [mem_unitsOne] at hkU ⊢
    simp only [Subgroup.coe_subtype, powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      map_mul, map_pow, norm_mul, norm_pow, hv, one_mul] at hkU
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hidx).1 hkU
  have hpow : (⟨w, hwU⟩ : unitsOne p K) ^ V₀.index ∈ V₀ := Subgroup.pow_index_mem V₀ _
  exact (V₀.map (unitsOne p K).subtype).mul_mem ⟨v₀, hv₀, rfl⟩ ⟨_, hpow, rfl⟩

/-- The index of the preimage of `V` in `O_K^×` is the index of `V` in `latticeH p K ⊤`. -/
lemma index_comap_toOxMu (V : Subgroup (OxMuBar p)) :
    (V.comap (toOxMu p K)).index = V.relIndex (latticeH p K ⊤) := by
  have h1 : V.comap (toOxMu p K) =
      (V.subgroupOf (toOxMu p K).range).comap (toOxMu p K).rangeRestrict := by
    ext k
    simp [Subgroup.mem_subgroupOf]
  rw [h1, Subgroup.index_comap_of_surjective _ (toOxMu p K).rangeRestrict_surjective,
    latticeH_top_eq_range]
  rfl

/-- **A unit of norm one in a norm group is the norm of a unit of norm one.** -/
lemma exists_normUnits_eq (L : PadicField.AbFin K (PadicAlgCl p)) (k : unitsOne p K)
    (hk : (k : Kˣ) ∈ PadicField.normGroup K L.1) :
    ∃ y : unitsOne p L.1, normUnits L.1 y = k := by
  obtain ⟨y, hy⟩ := hk
  have hy' : Algebra.norm K ((y : L.1ˣ) : L.1) = ((k : Kˣ) : K) := congrArg Units.val hy
  have hyU : y ∈ unitsOne p L.1 := by
    rw [mem_unitsOne]
    exact norm_eq_one_of_norm_norm L.1 _ (by rw [hy']; exact k.2)
  exact ⟨⟨y, hyU⟩, Subtype.ext hy⟩

lemma normUnits_mem_normGroup (L : PadicField.AbFin K (PadicAlgCl p)) (y : unitsOne p L.1) :
    ((normUnits L.1 y : unitsOne p K) : Kˣ) ∈ PadicField.normGroup K L.1 :=
  ⟨y, rfl⟩

variable [FiniteDimensional ℚ_[p] K]

/-- `V' ⊔ (Kˣ)^m` has finite index for `m ≠ 0`: `(Kˣ)^m` contains the norm group of a finite
abelian extension (`PadicField.exists_abFin_normGroup_le_pow'`). -/
lemma index_sup_powRange_ne_zero (V' : Subgroup Kˣ) {m : ℕ} (hm : m ≠ 0) :
    (V' ⊔ (powMonoidHom m : Kˣ →* Kˣ).range).index ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := PadicField.exists_abFin_normGroup_le_pow' (p := p) (K := K)
    (Ω := PadicAlgCl p) (Nat.pos_of_ne_zero hm)
  have hle : PadicField.normGroup K L₀.1 ≤ V' ⊔ (powMonoidHom m : Kˣ →* Kˣ).range :=
    fun z hz => by
      obtain ⟨y, rfl⟩ := hL₀ z hz
      exact Subgroup.mem_sup_right ⟨y, rfl⟩
  have h1 := Subgroup.index_dvd_of_le hle
  rw [PadicField.index_normGroup_eq_finrank (p := p)] at h1
  exact ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' h1

/-- **Every element of `Ism(G_K)` maps each subgroup of finite index of `latticeH p K ⊤` into
itself** (norm maps and the local existence theorem). -/
theorem mem_of_mem_of_relIndex_ne_zero {ι : OxMuBar p ≃* OxMuBar p} (hι : ι ∈ Ism p K)
    {V : Subgroup (OxMuBar p)} (hVle : V ≤ latticeH p K ⊤)
    (hV : V.relIndex (latticeH p K ⊤) ≠ 0) {x : OxMuBar p} (hx : x ∈ V) : ι x ∈ V := by
  classical
  -- `V₀`: the preimage of `V` in `O_K^×`, of finite index
  have hV₀ : (V.comap (toOxMu p K)).index ≠ 0 := by rwa [index_comap_toOxMu]
  -- the local existence theorem: `V' ⊔ (Kˣ)^m = N_{L/K} Lˣ`
  obtain ⟨L, hL⟩ := PadicField.existence (p := p) (Ω := PadicAlgCl p) _
    (index_sup_powRange_ne_zero ((V.comap (toOxMu p K)).map (unitsOne p K).subtype) hV₀)
  -- write `x = N_{L/K}(y) mod μ = normQ L (y mod μ)`
  have hxr : x ∈ (toOxMu p K).range := by
    rw [← latticeH_top_eq_range K]
    exact hVle hx
  obtain ⟨k, rfl⟩ := hxr
  have hk : (k : Kˣ) ∈ PadicField.normGroup K L.1 := by
    rw [hL]
    exact Subgroup.mem_sup_left ⟨k, hx, rfl⟩
  obtain ⟨y, rfl⟩ := exists_normUnits_eq L k hk
  rw [← normQ_toOxMu, map_normQ L.1 ι hι.1]
  -- `ι (y mod μ)` lies in `latticeH p K G_L` (`G_L` is open), hence comes from `O_L^×`
  have hlat : ι (toOxMu p L.1 y) ∈ latticeH p K L.1.fixingSubgroup :=
    (hι.2 _ (IntermediateField.fixingSubgroup_isOpen L.1) _).1
      ((latticeH_fixingSubgroup_eq_range L.1).ge ⟨y, rfl⟩)
  rw [latticeH_fixingSubgroup_eq_range] at hlat
  obtain ⟨y', hy'⟩ := hlat
  rw [← hy', normQ_toOxMu]
  -- `N_{L/K}(y')` is a unit of norm one in `V' ⊔ (Kˣ)^m`, hence in `V'`
  have hmem : ((normUnits L.1 y' : unitsOne p K) : Kˣ) ∈
      ((V.comap (toOxMu p K)).map (unitsOne p K).subtype ⊔
        (powMonoidHom (V.comap (toOxMu p K)).index : Kˣ →* Kˣ).range) := by
    rw [← hL]
    exact normUnits_mem_normGroup L y'
  have h2 := mem_of_mem_sup_powRange (V.comap (toOxMu p K)) hV₀ hmem (normUnits L.1 y').2
  rw [Subgroup.mem_map] at h2
  obtain ⟨k', hk', hkk'⟩ := h2
  have hk'' : k' = normUnits L.1 y' := Subtype.ext hkk'
  rw [← hk'']
  exact hk'

/-- **`Ism(G_K)` maps each subgroup of finite index of `latticeH p K ⊤` onto itself.** -/
theorem map_eq_of_relIndex_ne_zero {ι : OxMuBar p ≃* OxMuBar p} (hι : ι ∈ Ism p K)
    {V : Subgroup (OxMuBar p)} (hVle : V ≤ latticeH p K ⊤)
    (hV : V.relIndex (latticeH p K ⊤) ≠ 0) : V.map ι.toMonoidHom = V := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_of_mem_of_relIndex_ne_zero hι hVle hV hx
  · intro x hx
    refine ⟨ι.symm x, mem_of_mem_of_relIndex_ne_zero ((Ism p K).inv_mem hι) hVle hV hx, ?_⟩
    simp

end Main

/-! ### At the local data of initial Θ-data -/

section Theta

variable (D : InitialThetaData.{0}) (v : Vnon D)

/-- `L_v = ι(K_v)` is finite over `ℚ_{p_v}` (as `KummerRigid.finiteDimensional_Lv_rigid`). -/
theorem finiteDimensional_Lv : FiniteDimensional ℚ_[pv D v] (Lv D v) := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  exact LinearEquiv.finiteDimensional (eL (pv D v) (Kv D v)).toLinearEquiv

/-- **`Ism(G_v)` maps each subgroup of finite index of `O_{K_v}^{×μ}` onto itself**, for
`v ∈ V^non` of initial Θ-data. -/
theorem IsmV.map_eq_of_relIndex_ne_zero {ι : OxMuBar (pv D v) ≃* OxMuBar (pv D v)}
    (hι : ι ∈ IsmV D v) {V : Subgroup (OxMuBar (pv D v))}
    (hVle : V ≤ latticeH (pv D v) (Lv D v) ⊤)
    (hV : V.relIndex (latticeH (pv D v) (Lv D v) ⊤) ≠ 0) : V.map ι.toMonoidHom = V := by
  haveI := finiteDimensional_Lv D v
  exact IsmNorm.map_eq_of_relIndex_ne_zero hι hVle hV

end Theta

end IsmNorm

end WallEquiv

end Iut
