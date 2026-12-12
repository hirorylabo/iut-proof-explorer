/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.Synthesis

/-!
# Fidelity of the (Ind2)-model: the tier cut out by open-subgroup stability

Nothing here proves `Wall`, `SSIneq`, `Cor312VariantHolds` or ABC. The file measures how far
`tensorAut` (`IndAut.lean`), the class used by `ind2Term`, `gap` and `gap_pos`, is from the
(Ind2)-indeterminacy of IUT III, Theorem 3.11, taken alone.

## (Ind2) alone

[IUTchII], Example 1.8 (iv) defines `Ism(G)` as the `G`-equivariant automorphisms of the
ind-topological module `O^{×μ}(G)` which, for every open subgroup `H ⊆ G`, preserve the lattice
in `O^{×μ}(G)^H` given by the image of `O^×(G)^H` (upstream: `Multiradial.PrimeStrip.Ism`).
(Ind2) acts by independent copies of `Ism` on each direct summand of each tensor factor
([IUTchIII], Theorem 3.11). Minamide–Tsujimura (RIMS-1973, Theorem F) prove `Ism(G_K) = ℤ_p^×`.
A direct route to the part of this needed here: `f ∈ Ism(G_k)` commutes with the norm maps
`N_{L/k}` (sums over `G_k/G_L`) and preserves each lattice `O_L^{×μ}`, so its restriction to
`O_k^{×μ}` preserves every norm subgroup; by the local existence theorem every open subgroup of
`O_k^{×μ}` is one, and via `log`, `O_k^{×μ} ≅ log(O_k^×) = 2p·𝓘_v`. Hence the restriction of `f`
to the log-shell stabilizes **every open `ℤ_p`-submodule of `𝓘_v`**. That step is *not*
formalized here (the model has no absolute Galois groups). What is formalized is everything
after it:

* `exists_eq_smul_of_forall_pow_smul_le`: over a Noetherian local domain, an endomorphism of a
  finite free module that stabilizes every submodule containing some `𝔪^n·M` is a scalar
  (Krull's intersection theorem and `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`).
* `OpenStable`, `exists_eq_smul_of_openStable`: a factor automorphism in `factorAut` stabilizing
  every open `ℤ_p`-submodule of `𝓘_v` is multiplication by some `a ∈ ℤ_p`.
* `openStableAut`: the tensor products of such factor automorphisms. It contains
  `unitScalarAut` (`unitScalarAut_subset_openStableAut`), lies in `tensorAut`
  (`openStableAut_subset_tensorAut`), and consists of `ℤ_p`-scalars
  (`exists_eq_smul_of_mem_openStableAut`).
* `ind2TermWith_openStableAut_eq_zero`, `gapOpenStable_eq_zero`, `gapOpenStable_lt_gap`: the
  gap for this tier is `0`, strictly below `Δ(D) = gap D > 0`.

## What this does not say

(Ind2) alone, and (Ind2) with the field automorphisms (`Ind2Tiers.gapFieldUnit_eq_zero`), give no
gap. The actual indeterminacy also contains (Ind1), whose automorphisms of `G_v` need not come
from field automorphisms; their induced maps `α_+` preserve the log-shell, so they lie in
`factorAut`, but they are not modelled by any smaller tier of this repository. Urahigashi
(Zenodo 10.5281/zenodo.24572663, Theorem 7.1; not checked here) states that at small places
(`p` odd, `e ≤ p - 2`) the classes `⊗_i c_i·α_{i,+}` reach the same hull as the factorwise
lattice automorphisms. If that holds, `gap_pos` is not an artifact of `tensorAut` at those
places: granting it, the gap there comes from (Ind1), not from the model's enlargement.
-/

namespace Iut

namespace WallEquiv

namespace Ind2Fidelity

open NumberField LocalConstruct Ind2Tiers
open scoped TensorProduct Pointwise

/-! ### Linear algebra: stabilizing all open submodules forces a scalar -/

section Algebra

variable {R M : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

omit [IsDomain R] in
/-- If `f` stabilizes every submodule containing some `𝔪^n·M`, then `f v ∈ R·v` for every `v`
(Krull's intersection theorem on `M ⧸ R·v`). -/
theorem mem_span_singleton_of_forall_pow_smul_le (f : M →ₗ[R] M)
    (hf : ∀ (n : ℕ) (N : Submodule R M), (IsLocalRing.maximalIdeal R) ^ n • ⊤ ≤ N →
      N.map f ≤ N) (v : M) : f v ∈ R ∙ v := by
  set m := IsLocalRing.maximalIdeal R
  have key : ∀ n : ℕ, (R ∙ v).mkQ (f v) ∈ (m ^ n • ⊤ : Submodule R (M ⧸ (R ∙ v))) := by
    intro n
    have h1 : f v ∈ (R ∙ v) ⊔ m ^ n • ⊤ :=
      hf n _ le_sup_right (Submodule.mem_map_of_mem
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, map_add, (Submodule.mkQ_apply _ a).trans
      ((Submodule.Quotient.mk_eq_zero _).mpr ha), zero_add]
    have hle : (m ^ n • ⊤ : Submodule R M).map (R ∙ v).mkQ ≤ m ^ n • ⊤ := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    exact hle (Submodule.mem_map_of_mem hb)
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⧸ (R ∙ v)) m
    (Ideal.IsMaximal.ne_top inferInstance)
  have hmem : (R ∙ v).mkQ (f v) ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule R (M ⧸ (R ∙ v))) :=
    Submodule.mem_iInf _ |>.mpr key
  rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

/-- **Stabilizing every open submodule forces a homothety**: over a Noetherian local domain, an
endomorphism of a finite free module that maps every submodule `N ⊇ 𝔪^n·M` into itself is
multiplication by a scalar. -/
theorem exists_eq_smul_of_forall_pow_smul_le [Module.Free R M] (f : M →ₗ[R] M)
    (hf : ∀ (n : ℕ) (N : Submodule R M), (IsLocalRing.maximalIdeal R) ^ n • ⊤ ≤ N →
      N.map f ≤ N) : ∃ a : R, f = a • 1 := by
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun v hli => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (mem_span_singleton_of_forall_pow_smul_le f hf v)
  have h := LinearIndependent.pair_iff.mp hli a (-1) (by rw [neg_one_smul, ← ha, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

end Algebra

/-! ### Factor automorphisms stabilizing every open sublattice of the log-shell -/

section Factor

universe u

variable {K : Type u} [Field K] [NumberField K] (p : Nat.Primes) (v : Place K)

/-- **Open-subgroup stability of a factor automorphism**: `g` maps into itself every
`ℤ_p`-submodule `N` with `𝔪^n·𝓘_v ≤ N ≤ 𝓘_v` (the open subgroups of the log-shell). By local
class field theory this holds for the restriction of every element of `Ism`, see the module
docstring; that implication is not formalized. -/
def OpenStable (g : Factor K p v ≃ₗ[ℚ_[p]] Factor K p v) : Prop :=
  ∀ (n : ℕ) (N : Submodule ℤ_[p] (Factor K p v)),
    (IsLocalRing.maximalIdeal ℤ_[p]) ^ n • factorLogShellSubmodule p v ≤ N →
    N ≤ factorLogShellSubmodule p v → ∀ x ∈ N, g x ∈ N

variable {p v}

/-- **An open-stable factor automorphism is a `ℤ_p`-scalar** on the whole factor. -/
theorem exists_eq_smul_of_openStable {g : Factor K p v ≃ₗ[ℚ_[p]] Factor K p v}
    (hg : g ∈ factorAut p v) (hs : OpenStable p v g) :
    ∃ a : ℤ_[p], ∀ x, g x = ((a : ℤ_[p]) : ℚ_[p]) • x := by
  set Λ := factorLogShellSubmodule p v
  have hmaps : ∀ x ∈ Λ, (g.toLinearMap.restrictScalars ℤ_[p]) x ∈ Λ := by
    intro x hx
    change g x ∈ factorLogShell p v
    rw [← hg]
    exact ⟨x, hx, rfl⟩
  let gΛ : Λ →ₗ[ℤ_[p]] Λ := (g.toLinearMap.restrictScalars ℤ_[p]).restrict hmaps
  have hgΛ : ∀ y : Λ, ((gΛ y : Λ) : Factor K p v) = g y := fun _ => rfl
  obtain ⟨a, ha⟩ := exists_eq_smul_of_forall_pow_smul_le gΛ fun n N' hN' => by
    rintro _ ⟨y, hy, rfl⟩
    have hN : (IsLocalRing.maximalIdeal ℤ_[p]) ^ n • Λ ≤ N'.map Λ.subtype := by
      have := Submodule.map_mono (f := Λ.subtype) hN'
      rwa [Submodule.map_smul'', Submodule.map_subtype_top] at this
    obtain ⟨z, hz, hzy⟩ := hs n _ hN (Submodule.map_subtype_le _ _) y ⟨y, hy, rfl⟩
    have : z = gΛ y := Subtype.ext (by rw [hgΛ]; exact hzy)
    rw [← this]
    exact hz
  have hΛ : ∀ x ∈ Λ, g x = ((a : ℤ_[p]) : ℚ_[p]) • x := by
    intro x hx
    have := congrArg (fun φ : Λ →ₗ[ℤ_[p]] Λ => ((φ ⟨x, hx⟩ : Λ) : Factor K p v)) ha
    simp only [hgΛ, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul] at this
    exact this
  refine ⟨a, fun x => ?_⟩
  obtain ⟨n, hn⟩ := exists_smul_mem_factorLogShell p v x
  have hp0 : ((p : ℕ) : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have h := hΛ _ hn
  rw [map_smul, smul_comm] at h
  exact smul_right_injective _ hp0 h

/-- The identity is open-stable. -/
lemma openStable_refl : OpenStable p v (LinearEquiv.refl ℚ_[p] (Factor K p v)) :=
  fun _ _ _ _ _ hx => hx

/-- A `ℤ_p^×`-scalar (the scalar action of `Ism`) is open-stable. -/
lemma openStable_smulOfUnit (u : ℤ_[p]ˣ) :
    OpenStable p v (LinearEquiv.smulOfUnit (unitToRat u)) := by
  intro _ N _ _ x hx
  rw [smulOfUnit_apply', ← padicInt_smul_factor]
  exact N.smul_mem _ hx

end Factor

/-! ### The open-stable tier -/

section Tier

universe u

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K)

/-- **The open-stable tier** `openStableAut p c`: tensor products `⊗_j g_j` of factor
automorphisms `g_j ∈ factorAut` that stabilize every open `ℤ_p`-submodule of `𝓘_{c j}`. Granting
the class-field-theoretic step of the module docstring (or `Ism(G_K) = ℤ_p^×`, Minamide–Tsujimura),
it contains the image of (Ind2) alone, i.e. of independent copies of `Ism` on the factors. It
does not contain the maps induced by non-geometric automorphisms of `G_v` in (Ind1). -/
def openStableAut : Set (Tensor K (.finite p) c → Tensor K (.finite p) c) :=
  {φ | ∃ g : ∀ j, Factor K p (c j) ≃ₗ[ℚ_[p]] Factor K p (c j),
    (∀ j, g j ∈ factorAut p (c j) ∧ OpenStable p (c j) (g j)) ∧
      ⇑(PiTensorProduct.congr g) = φ}

/-- `openStableAut ⊆ tensorAut`. -/
theorem openStableAut_subset_tensorAut : openStableAut p c ⊆ tensorAut p c := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, fun j => (hg j).1, rfl⟩

lemma id_mem_openStableAut : id ∈ openStableAut p c := by
  refine ⟨fun _ => LinearEquiv.refl _ _, fun _ => ⟨by simp [factorAut], openStable_refl⟩, ?_⟩
  ext x
  change PiTensorProduct.congr (fun _ => LinearEquiv.refl _ _) x = x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m => rw [map_smul, PiTensorProduct.congr_tprod]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- **Every element of the open-stable tier is a `ℤ_p`-scalar**: `⊗_j (a_j·) = (∏_j a_j)·`. -/
theorem exists_eq_smul_of_mem_openStableAut {φ : Tensor K (.finite p) c → Tensor K (.finite p) c}
    (hφ : φ ∈ openStableAut p c) :
    ∃ a : ℤ_[p], ∀ x, φ x = ((a : ℤ_[p]) : ℚ_[p]) • x := by
  classical
  obtain ⟨g, hg, rfl⟩ := hφ
  choose a ha using fun j => exists_eq_smul_of_openStable (hg j).1 (hg j).2
  refine ⟨∏ j, a j, fun x => ?_⟩
  have hcast : ((∏ j, a j : ℤ_[p]) : ℚ_[p]) = ∏ j, ((a j : ℤ_[p]) : ℚ_[p]) :=
    map_prod (PadicInt.Coe.ringHom (p := p)) a Finset.univ
  rw [hcast]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, PiTensorProduct.congr_tprod, smul_comm]
    congr 1
    have : (fun j => g j (m j)) = fun j => ((a j : ℤ_[p]) : ℚ_[p]) • m j := funext fun j => ha j _
    rw [this, MultilinearMap.map_smul_univ]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- **The `ℤ_p^×`-scalars lie in the open-stable tier** (the packet is indexed by a nonempty
family): the tier sits between the scalar action of `Ism` and `tensorAut`. -/
theorem unitScalarAut_subset_openStableAut [Nonempty ι] :
    unitScalarAut p c ⊆ openStableAut p c := by
  classical
  rintro φ ⟨u, hφ⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let g : ∀ j, Factor K p (c j) ≃ₗ[ℚ_[p]] Factor K p (c j) := fun j =>
    if j = j₀ then LinearEquiv.smulOfUnit (unitToRat u) else LinearEquiv.refl _ _
  refine ⟨g, fun j => ?_, ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      simp only [g, if_true]
      exact ⟨smul_unit_image_factorLogShell_eq _ u, openStable_smulOfUnit u⟩
    · simp only [g, hj, if_false]
      exact ⟨by simp [factorAut], openStable_refl⟩
  · funext x
    rw [hφ x]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      rw [map_smul, PiTensorProduct.congr_tprod, smul_comm]
      congr 1
      have : (fun j => g j (m j)) =
          Function.update m j₀ (((u : ℤ_[p]) : ℚ_[p]) • m j₀) := by
        funext j
        by_cases hj : j = j₀
        · subst hj
          simp [g]
          rfl
        · simp [g, hj]
      rw [this, MultilinearMap.map_update_smul, Function.update_eq_self]
    | add x y hx hy => rw [map_add, smul_add, hx, hy]

/-- **`ℤ_p`-scalars never enlarge the hull**: for every `φ` in the open-stable tier and every
`s`, `φ(s·⊗𝓘) ⊆ s·hull(⊗𝓘)`. -/
theorem openStableAut_image_subset (s : Tensor K (.finite p) c) :
    ∀ φ ∈ openStableAut p c, φ '' (s • tensorLogShell p c) ⊆
      s • LocalTheory.leastHull (.finite p) c (tensorLogShell p c) := by
  intro φ hφ
  obtain ⟨a, ha⟩ := exists_eq_smul_of_mem_openStableAut p c hφ
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hy' : ((a : ℤ_[p]) : ℚ_[p]) • y ∈ tensorLogShell p c := by
    rw [← padicInt_smul_def]
    exact Submodule.smul_mem _ _ hy
  refine ⟨((a : ℤ_[p]) : ℚ_[p]) • y, LocalTheory.subset_leastHull
    (LocalTheory.shell_admissible p c) hy', ?_⟩
  beta_reduce
  rw [ha, smul_eq_mul, smul_eq_mul, mul_smul_comm]

end Tier

/-- The family `openStableAut`. -/
def openStableAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => openStableAut p c

/-! ### The gap for the open-stable tier -/

section Gap

open Wall

variable {D : InitialThetaData.{0}}

/-- **The (Ind2)-term of the open-stable tier vanishes** at every capsule, prime and tuple. -/
theorem ind2TermWith_openStableAut_eq_zero (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ind2TermWith D i p c (openStableAut p _) = 0 :=
  ind2TermWith_eq_zero_of_image_subset i p c
    ((openStableAut_subset_tensorAut p _).trans (tensorAut_subset_latticeAut p _))
    (id_mem_openStableAut p _) fun φ hφ => openStableAut_image_subset p _ _ φ hφ

variable (D)

/-- **The open-stable gap is `0`.** -/
theorem gapOpenStable_eq_zero : gapWith D (openStableAutFamily D.Kt) = 0 :=
  gapWith_eq_zero_of_forall D _ fun i p c => ind2TermWith_openStableAut_eq_zero i p c

/-- **The open-stable gap is strictly below `Δ(D)`**: `0 = gapWith openStableAut < gap D`. The
whole of `gap_pos` comes from `tensorAut` minus the open-stable tier (which still contains the
maps induced by (Ind1)). -/
theorem gapOpenStable_lt_gap : gapWith D (openStableAutFamily D.Kt) < gap D := by
  rw [gapOpenStable_eq_zero]
  exact gap_pos

/-- **An escaping automorphism is never open-stable**: some element of `tensorAut` at some
capsule, prime and tuple moves `q^{j²}·⊗𝓘` outside `q^{j²}·hull(⊗𝓘)` (by `gap_pos`), and no such
element lies in the open-stable tier. -/
theorem exists_tensorAut_not_openStableAut :
    ∃ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
      (φ : LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) →
        LocalTheory.Tensor D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)),
      φ ∈ tensorAut p (LocalTheory.tuple D.placeSect _ c) ∧
        φ ∉ openStableAut p (LocalTheory.tuple D.placeSect _ c) := by
  by_contra h
  push Not at h
  have h0 : gap D = 0 := by
    rw [gap_eq_zero_iff_images]
    intro i p c φ hφ
    exact openStableAut_image_subset p _ _ φ (h i p c φ hφ)
  exact (gap_pos (D := D)).ne' h0

end Gap

end Ind2Fidelity

end WallEquiv

end Iut
