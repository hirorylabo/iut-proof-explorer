/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuous additive maps are `ℤ_p`-linear and `ℚ_p`-linear

The `p`-adic analogue of Mathlib's `map_real_smul` (`Mathlib/Topology/Instances/RealVectorSpace`):

* `map_smul_of_continuous_padicInt`: a continuous additive map between topological
  `ℤ_p`-modules commutes with the action of `ℤ_p` (`ℕ` is dense in `ℤ_p`,
  `PadicInt.denseRange_natCast`).
* `map_smul_of_continuous_padic`: a continuous additive map between topological `ℚ_p`-vector
  spaces is `ℚ_p`-linear (`ℚ` is dense in `ℚ_p`, `Padic.denseRange_ratCast`).

Only Mathlib is imported. Mathlib has the real case (`map_real_smul`) but, at the pinned
revision, no `p`-adic one (searched: `map_ratCast_smul` and `denseRange_ratCast` users).
-/

namespace Iut

namespace WallEquiv

namespace PadicSmul

variable {p : ℕ} [Fact p.Prime]

section PadicInt

variable {E : Type*} [AddCommGroup E] [Module ℤ_[p] E] [TopologicalSpace E]
  [ContinuousSMul ℤ_[p] E]
  {F : Type*} [AddCommGroup F] [Module ℤ_[p] F] [TopologicalSpace F] [ContinuousSMul ℤ_[p] F]
  [T2Space F]

/-- **A continuous additive map between topological `ℤ_p`-modules is `ℤ_p`-linear.** -/
theorem map_smul_of_continuous_padicInt {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F]
    (f : G) (hf : Continuous f) (c : ℤ_[p]) (x : E) : f (c • x) = c • f x :=
  suffices (fun c : ℤ_[p] => f (c • x)) = fun c : ℤ_[p] => c • f x from congr_fun this c
  PadicInt.denseRange_natCast.equalizer (hf.comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const)
    (funext fun n => by simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul, map_nsmul])

end PadicInt

section Padic

variable {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] [TopologicalSpace E]
  [ContinuousSMul ℚ_[p] E]
  {F : Type*} [AddCommGroup F] [Module ℚ_[p] F] [TopologicalSpace F] [ContinuousSMul ℚ_[p] F]
  [T2Space F]

/-- **A continuous additive map between topological `ℚ_p`-vector spaces is `ℚ_p`-linear.** -/
theorem map_smul_of_continuous_padic {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F]
    (f : G) (hf : Continuous f) (c : ℚ_[p]) (x : E) : f (c • x) = c • f x :=
  suffices (fun c : ℚ_[p] => f (c • x)) = fun c : ℚ_[p] => c • f x from congr_fun this c
  (Padic.denseRange_ratCast p).equalizer (hf.comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const)
    (funext fun r => map_ratCast_smul f ℚ_[p] ℚ_[p] r x)

/-- The restriction of `map_smul_of_continuous_padic` to `ℤ_p ⊆ ℚ_p`. -/
theorem map_padicInt_smul_of_continuous_padic {G : Type*} [FunLike G E F]
    [AddMonoidHomClass G E F] (f : G) (hf : Continuous f) (c : ℤ_[p]) (x : E) :
    f ((c : ℚ_[p]) • x) = (c : ℚ_[p]) • f x :=
  map_smul_of_continuous_padic f hf (c : ℚ_[p]) x

/-- **A continuous additive map between topological `ℚ_p`-vector spaces, as a continuous
`ℚ_p`-linear map.** -/
def toPadicLinearMap (p : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E] [Module ℚ_[p] E]
    [TopologicalSpace E] [ContinuousSMul ℚ_[p] E] {F : Type*} [AddCommGroup F] [Module ℚ_[p] F]
    [TopologicalSpace F] [ContinuousSMul ℚ_[p] F] [T2Space F] (f : E →+ F) (hf : Continuous f) :
    E →L[ℚ_[p]] F :=
  ⟨{ toFun := f
     map_add' := f.map_add
     map_smul' := map_smul_of_continuous_padic f hf }, hf⟩

@[simp]
theorem coe_toPadicLinearMap (f : E →+ F) (hf : Continuous f) :
    ⇑(toPadicLinearMap p f hf) = f :=
  rfl

end Padic

end PadicSmul

end WallEquiv

end Iut
