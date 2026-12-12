/-
Copyright (c) 2026 Luna@os0x.com. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luna@os0x.com
-/
import Iut.WallEquiv.Ind2Fidelity
import Iut.WallEquiv.IsmLog

/-!
# Statements of steps 3 and 4 of Problem 8 (c) and of `gapIsm_eq_zero`

Problem 8 (c) of `OPEN_PROBLEMS.md` asks for a Lean bridge from IUT's `Ism(G_v)` to the
open-stable tier `Ind2Fidelity.openStableAut`, whose gap is `0` (`gapOpenStable_eq_zero`). Steps 1
and 2 are proved in `Iut/WallEquiv/IsmLog.lean`. This file only **states** the rest, as
`Prop`-valued definitions, for review before the proofs; it proves nothing.

* `IsmLinearStatement p K` (step 3): `ismLogEquiv ι` is `ℚ_p`-linear on `K`.
  Proved in `Iut/WallEquiv/IsmLinear.lean` (`IsmLinear.ismLinearStatement`).
* `IsmFactorStatement p v` (step 4): `ι` induces, through `L_v = ι(K_v) ≃ K_v` and `factorMk`,
  an automorphism `g` of the factor `Factor K p v` with `g ∈ factorAut` and `OpenStable`.
  Open (a separate pull request).
* `GapIsmStatement D` (`gapIsm_eq_zero`): the gap computed with the image of (Ind2), i.e. with
  independent copies of `Ism` on the factors, is `0`. Open; it would follow from step 4 and
  `Ind2Tiers.ind2TermWith_eq_zero_of_image_subset` as `gapOpenStable_eq_zero` does.

None of these is about `Wall`, `SSIneq`, `Cor312VariantHolds` or ABC. Minamide–Tsujimura
(RIMS-1973, Theorem 7.4) prove `Ism(G_K) ≅ ℤ_p^×` on paper; the statements below are the
conclusions one expects from it, read on upstream's definitions (`Ism` without continuity,
`ismLogEquiv`, `Factor`), not new claims about IUT. Besides the definitions, the file proves only
the small checks listed next.

## Checks against triviality

* Step 3 is not automatic: `ismLogEquiv ι` is built on `ℚ ⊗ O^{×μ}` and is only `ℚ`-linear by
  construction. `ι = 1` and `ι = invMu` (`y ↦ -y`, upstream `ismLogEquiv_inv`) satisfy it.
* In step 4 and in `ismFactorAut`, the clause `InducedBy` ties `g` to `ι`: `factorMk` is
  injective over `p` and `iota` is injective, so `g` is determined by `ι`. Without it, `g = id`
  would make step 4 trivial.
* `ismAut p c` contains the identity (`id_mem_ismAut`, from `ι = 1`, `ismLogEquiv_one`), so
  `GapIsmStatement` is not about `gapWith` at an empty family (which need not be `0`).
* `ismAt_eq_ismV`: at the place `v̲ = sectFin v` of initial Θ-data, `IsmAt` is `IsmV D v`
  (by `rfl`), the `Ism` of `Iut/WallEquiv/IsmNorm.lean` and `IsmLog.lean`.
-/

noncomputable section

namespace Iut

namespace WallEquiv

namespace IsmStatements

open NumberField LocalConstruct Ind2Tiers Ind2Fidelity Multiradial.PrimeStrip IsmLog

/-! ### Step 3 -/

/-- **Step 3**: for `ι ∈ Ism p K`, `ismLogEquiv ι` is `ℚ_p`-linear on `K`.

IUT: [IUTchII] Example 1.8 (iv) takes `Ism(G)` to be automorphisms of the *topological* module
`O^{×μ}(G)`; through `log`, continuity becomes the `ℤ_p`-, hence `ℚ_p`-linearity on `𝓘_K ⊗ ℚ = K`
used in [IUTchIII] Proposition 1.2 (vi). Upstream's `Ism` omits continuity, so here it is to be
derived (from step 2), not assumed. -/
def IsmLinearStatement (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Prop :=
  ∀ ι ∈ Ism p K, ∀ (c : ℚ_[p]) (y : PadicAlgCl p), y ∈ K →
    Reconstruction.ismLogEquiv (toRec ι) (c • y) = c • Reconstruction.ismLogEquiv (toRec ι) y

/-- `ι = 1` induces the identity (a check that the statements below are not vacuous). -/
lemma ismLogEquiv_one {p : ℕ} [Fact p.Prime] (y : PadicAlgCl p) :
    Reconstruction.ismLogEquiv (toRec (1 : OxMuBar p ≃* OxMuBar p)) y = y := by
  obtain ⟨z, rfl⟩ := (Reconstruction.logEquivMu p (PadicAlgCl p)).surjective y
  rw [Reconstruction.ismLogEquiv_logEquivMu]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-! ### Step 4 -/

section Factor

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (v : Place K)

/-- The finite place under `v` with its `ℚ_p`-algebra structure, for `v` over `p`. -/
abbrev padicAlgAt (h : IsOver K p v) : Algebra ℚ_[p] (completionAt K (finPart K v)) :=
  padicAlgebra h.residueChar_finPart

lemma isAlgebraic_padicAlgAt (h : IsOver K p v) :
    letI := padicAlgAt p v h
    Algebra.IsAlgebraic ℚ_[p] (completionAt K (finPart K v)) :=
  letI := padicAlgAt p v h
  haveI : FiniteDimensional ℚ_[p] (completionAt K (finPart K v)) :=
    finite_padicAlgebra h.residueChar_finPart
  Algebra.IsAlgebraic.of_finite _ _

/-- `Ism(G_v)` for `v` over `p`: upstream `Ism p L_v` with `L_v = ι(K_v) ⊆ \bar{ℚ}_p`. For the
place `v̲ = sectFin v` of initial Θ-data this is `IsmV D v`. -/
def IsmAt (h : IsOver K p v) : Subgroup (OxMuBar (p : ℕ) ≃* OxMuBar (p : ℕ)) :=
  letI := padicAlgAt p v h
  haveI := isAlgebraic_padicAlgAt p v h
  Ism (p : ℕ) (Lfield (p : ℕ) (completionAt K (finPart K v)))

variable {p v}

/-- **`g` is induced by `ι`**: on the factor `K_v` (via `factorMk`) and on `L_v ⊆ \bar{ℚ}_p` (via
`iota`), `g` is `ismLogEquiv ι`. -/
def InducedBy (h : IsOver K p v) (ι : OxMuBar (p : ℕ) ≃* OxMuBar (p : ℕ))
    (g : Factor K p v ≃ₗ[ℚ_[p]] Factor K p v) : Prop :=
  letI := padicAlgAt p v h
  haveI := isAlgebraic_padicAlgAt p v h
  ∀ z : completionAt K (finPart K v), ∃ z' : completionAt K (finPart K v),
    g (factorMk p v z) = factorMk p v z' ∧
      iota (p : ℕ) _ z' = Reconstruction.ismLogEquiv (toRec ι) (iota (p : ℕ) _ z)

variable (p v)

/-- **Step 4**: every `ι ∈ Ism(G_v)` induces a factor automorphism `g` with `g ∈ factorAut` and
`OpenStable`.

IUT: [IUTchIII] Theorem 3.11 (Ind2) and Proposition 1.2 (vi): `Ism(G_v)` acts on the log-shell
`𝓘_v` of each factor; `factorAut` is this repository's model of that action and `OpenStable` the
property recorded in `Ind2Fidelity`. -/
def IsmFactorStatement : Prop :=
  ∀ h : IsOver K p v, ∀ ι ∈ IsmAt p v h, ∃ g : Factor K p v ≃ₗ[ℚ_[p]] Factor K p v,
    g ∈ factorAut p v ∧ OpenStable p v g ∧ InducedBy h ι g

/-- The factor automorphisms induced by `Ism(G_v)` (any automorphism of the zero factor when
`v` is not over `p`). -/
def ismFactorAut : Set (Factor K p v ≃ₗ[ℚ_[p]] Factor K p v) :=
  {g | ∀ h : IsOver K p v, ∃ ι ∈ IsmAt p v h, InducedBy h ι g}

/-- The identity of the factor is induced by `ι = 1`. -/
lemma refl_mem_ismFactorAut : LinearEquiv.refl ℚ_[p] (Factor K p v) ∈ ismFactorAut p v :=
  fun h => ⟨1, (IsmAt p v h).one_mem, fun z => ⟨z, rfl, (ismLogEquiv_one _).symm⟩⟩

end Factor

/-- For initial Θ-data, `IsmAt` at the place `v̲ = sectFin v` is `IsmV D v`. -/
lemma ismAt_eq_ismV (D : InitialThetaData.{0}) (v : Vnon D)
    (h : IsOver D.Kt ⟨pv D v, Fact.out⟩ (Place.finite (D.V.sectFin v))) :
    IsmAt ⟨pv D v, Fact.out⟩ (Place.finite (D.V.sectFin v)) h = IsmV D v :=
  rfl

/-! ### `gapIsm_eq_zero` -/

section Gap

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

/-- **The image of (Ind2)** at a prime and a packet: tensor products `⊗_j g_j` of factor
automorphisms induced by independent elements of `Ism(G_{c j})`. -/
def ismAut (p : Nat.Primes) (c : ι → Place K) :
    Set (Tensor K (.finite p) c → Tensor K (.finite p) c) :=
  {φ | ∃ g : ∀ j, Factor K p (c j) ≃ₗ[ℚ_[p]] Factor K p (c j),
    (∀ j, g j ∈ ismFactorAut p (c j)) ∧ ⇑(PiTensorProduct.congr g) = φ}

/-- `ismAut p c` contains the identity (`ι = 1` on every factor). -/
lemma id_mem_ismAut (p : Nat.Primes) (c : ι → Place K) : id ∈ ismAut p c := by
  refine ⟨fun _ => LinearEquiv.refl _ _, fun j => refl_mem_ismFactorAut p (c j), ?_⟩
  ext x
  change PiTensorProduct.congr (fun _ => LinearEquiv.refl _ _) x = x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m => rw [map_smul, PiTensorProduct.congr_tprod]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- The family `ismAut`. -/
def ismAutFamily (K : Type) [Field K] [NumberField K] : IndFamily K :=
  fun p _ _ c => ismAut p c

/-- **`gapIsm_eq_zero`**: the gap computed with the image of (Ind2) alone is `0`.

IUT: the (Ind2) part of [IUTchIII] Theorem 3.11 in the hull of Corollary 3.12, compared with
[IUTchIV] Theorem 1.10, Step (v). Granting Minamide–Tsujimura, (Ind2) acts by `ℤ_p^×`-scalars, which
`Ind2Tiers.gapUnitScalar_eq_zero` already shows to give gap `0`; this statement asks for it on
upstream's `Ism`. -/
def GapIsmStatement (D : InitialThetaData.{0}) : Prop :=
  gapWith D (ismAutFamily D.Kt) = 0

end Gap

end IsmStatements

end WallEquiv

end Iut
