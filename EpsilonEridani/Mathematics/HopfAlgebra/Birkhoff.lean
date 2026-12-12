/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HopfAlgebra.ConnectedGraded
public import EpsilonEridani.Mathematics.HopfAlgebra.GradedTensorProduct
public import EpsilonEridani.Mathematics.HopfAlgebra.RotaBaxter.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The algebraic Birkhoff decomposition

Let `H` be a bialgebra over a commutative ring `R` with an `ℕ`-grading preserved by the
comultiplication and with degree-zero piece in the image of `R`, a connected graded bialgebra
(hence a Hopf algebra, `EpsilonEridani.HopfAlgebra.ofConnectedGrading`). Let `A` be a commutative
`R`-algebra and `T` a Rota–Baxter operator of weight `-1` on `A`. Every character
`φ : H →ₐ[R] A` has a *negative part* `φ₋`, the character determined by Bogoliubov's recursion

`φ₋ = η ∘ ε - T ∘ (φ₋ * (φ - η ∘ ε))`

in the convolution algebra, which on the augmentation ideal reads
`φ₋ x = -T (φ x + ∑ φ₋ x' * φ x'')`, the sum over the reduced coproduct, and a *positive part*
`φ₊ = φ₋ * φ = η ∘ ε + (id - T) ∘ (φ₋ * (φ - η ∘ ε))`, also a character. When `T` is idempotent
and `T 1 = 0`, as for the pole part `LaurentSeries.polePart` of Laurent series
(`LaurentSeries.isRotaBaxter_polePart`), `φ₋` sends the augmentation ideal into `T(A)`, `φ₊` takes
values in `ker T = (id - T)(A)`, and these two properties determine the pair: this is the algebraic
Birkhoff decomposition of Connes and Kreimer. In perturbative renormalisation, with `H` the Hopf
algebra of Feynman graphs, `φ` the dimensionally regularised Feynman rules and `T` the pole part,
`φ₋` is the counterterm map and `φ₊` the renormalised Feynman rules.

## Main definitions

* `EpsilonEridani.birkhoffNegPart`: the negative part `φ₋` of a character.
* `EpsilonEridani.birkhoffPosPart`: the positive part `φ₊ = φ₋ * φ` of a character.

## Main statements

* `EpsilonEridani.sub_comp_convMul_birkhoffNegPart`,
  `EpsilonEridani.eq_birkhoffNegPart_of_sub_comp_convMul_eq`: the negative part is the solution of
  Bogoliubov's recursion.
* `EpsilonEridani.toConv_birkhoffPosPart_algHom`, `EpsilonEridani.toConv_birkhoffPosPart`: the
  positive part is `φ₋ * φ`, among characters and among linear maps.
* `EpsilonEridani.birkhoffNegPart_congr_grading`, `EpsilonEridani.birkhoffPosPart_congr_grading`:
  the two parts do not depend on the choice of grading.
* `EpsilonEridani.birkhoffNegPart_apply`, `EpsilonEridani.birkhoffPosPart_apply`: the two parts
  pointwise.
* `EpsilonEridani.birkhoffNegPart_apply_mem_range`, `EpsilonEridani.birkhoffPosPart_apply_mem_ker`:
  the range conditions.
* `EpsilonEridani.eq_birkhoffNegPart`, `EpsilonEridani.eq_birkhoffPosPart`: the range conditions
  determine the decomposition.
* `EpsilonEridani.existsUnique_birkhoff`: the algebraic Birkhoff decomposition exists and is
  unique.

## Implementation notes

The recursion determines `φ₋` degree by degree because `φ - η ∘ ε` vanishes in degree zero. That
`φ₋` is multiplicative is where the Rota–Baxter identity is used: `φ₋ ∘ μ` and the exterior
product `φ₋ ⊠ φ₋` both solve the analogous recursion on `H ⊗ H` for `φ ⊠ φ = φ ∘ μ`, the second
by the Rota–Baxter identity, and that recursion has a unique solution
(`EpsilonEridani.existsUnique_sub_comp_convMul_eq`, applied to the total grading of `H ⊗ H`, which
the comultiplication preserves by `EpsilonEridani.isHomogeneous_comul_tensorProduct`). Neither
commutativity of `H` nor compatibility of the grading with the multiplication of `H` is needed,
and idempotency of `T` and `T 1 = 0` enter only through the range conditions and uniqueness.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem I", *Commun. Math. Phys.* **210** (2000) 249, Theorem 4.
* K. Ebrahimi-Fard, L. Guo and D. Kreimer, "Spitzer's identity and the algebraic Birkhoff
  decomposition in pQFT", *J. Phys. A* **37** (2004) 11037. The decomposition for a Rota–Baxter
  operator of weight `-1`.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365, §II.5.
-/

public section

open scoped TensorProduct
open TauCeti WithConv

namespace EpsilonEridani

section Birkhoff

variable {R H A : Type*} [CommRing R] [Ring H] [Bialgebra R H] [CommRing A] [Algebra R A]
  (G : InternalGrading R H ℕ)
  (hΔ : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) G.piece
    (G.tensorProduct G).piece 0)
  (h₀ : G.piece 0 ≤ 1) {T : A →ₗ[R] A}

include h₀ in
/-- On a bialgebra whose degree-zero piece lies in the image of the scalars, `φ - η ∘ ε` vanishes
in degree zero for every algebra map `φ`. -/
private theorem piece_zero_le_ker_sub_one (φ : H →ₐ[R] A) :
    G.piece 0 ≤ LinearMap.ker (toConv φ.toLinearMap - 1).ofConv := fun _ hx => by
  simp [AlgHom.eqOn_toConv_one_submodule_one φ (h₀ hx)]

/-- Bogoliubov's recursion `Y = 1 - T ∘ (Y * b)` pointwise:
`Y x = ε x - T ((Y * b) x)`. -/
private theorem ofConv_apply_of_sub_comp_convMul_eq {b Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * b).ofConv) = Y) (x : H) :
    Y.ofConv x = algebraMap R A (Coalgebra.counit x) - T ((Y * b).ofConv x) := by
  conv_lhs => rw [← hY]
  simp

/-- A linear map `T` with `T 1 = 0` vanishes on the image of the scalars. -/
private theorem map_algebraMap_eq_zero (hT₁ : T 1 = 0) (r : R) : T (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hT₁, smul_zero]

/-- A solution of Bogoliubov's recursion sends `1` to `1`. -/
private theorem map_one_of_sub_comp_convMul_eq (φ : H →ₐ[R] A) {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) : Y.ofConv 1 = 1 := by
  rw [ofConv_apply_of_sub_comp_convMul_eq hY]
  simp [LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

include h₀ in
/-- In the convolution algebra of `H ⊗ H`, `φ ⊠ φ - 1` vanishes in total degree zero. -/
private theorem piece_zero_le_ker_mulTensor_sub_one (φ : H →ₐ[R] A) :
    (G.tensorProduct G).piece 0 ≤ LinearMap.ker
      (WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) - 1).ofConv :=
  G.tensorProduct_piece_le_of_add_eq G fun p q hpq x hx y hy => by
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hpq
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (h₀ hx)
    obtain ⟨s, rfl⟩ := Submodule.mem_one.mp (h₀ hy)
    simp [mul_comm]

/-- If `Y` solves Bogoliubov's recursion for `φ`, then `Y ∘ μ` solves the recursion on `H ⊗ H` for
`φ ⊠ φ = φ ∘ μ`: precomposition with the multiplication `μ`, a coalgebra map, is a map of
convolution algebras and commutes with postcomposition with `T`. -/
private theorem convPrecomp_mulCoalgHom_eq (φ : H →ₐ[R] A) {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) :
    1 - toConv (T ∘ₗ ((Bialgebra.mulCoalgHom R H).convPrecomp Y *
      (WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) - 1)).ofConv) =
      (Bialgebra.mulCoalgHom R H).convPrecomp Y := by
  have hΦ : (Bialgebra.mulCoalgHom R H).convPrecomp (toConv φ.toLinearMap) =
      WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) := by
    rw [← AlgHom.toConv_toLinearMap_comp_mul']
    ext1
    rw [CoalgHom.convPrecomp_apply_ofConv, Bialgebra.toLinearMap_mulCoalgHom]
  have hpre : ∀ W : WithConv (H →ₗ[R] A), (Bialgebra.mulCoalgHom R H).convPrecomp
      (toConv (T ∘ₗ W.ofConv)) =
      toConv (T ∘ₗ ((Bialgebra.mulCoalgHom R H).convPrecomp W).ofConv) := fun W => by
    ext1
    rw [CoalgHom.convPrecomp_apply_ofConv, CoalgHom.convPrecomp_apply_ofConv, ofConv_toConv,
      ofConv_toConv, LinearMap.comp_assoc]
  conv_rhs => rw [← hY, map_sub, map_one, hpre, map_mul, map_sub, map_one, hΦ]

/-- If `Y` solves Bogoliubov's recursion for `φ` and `T` is a Rota–Baxter operator of weight `-1`,
then `Y ⊠ Y` solves the recursion on `H ⊗ H` for `φ ⊠ φ`. On `x ⊗ y`, writing `Y = η ∘ ε - T ∘ u`
with `u = Y * (φ - 1)`, this is the Rota–Baxter identity for `u x` and `u y`. -/
private theorem mulTensor_eq (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) :
    1 - toConv (T ∘ₗ (WithConv.mulTensor Y Y *
      (WithConv.mulTensor (toConv φ.toLinearMap) (toConv φ.toLinearMap) - 1)).ofConv) =
      WithConv.mulTensor Y Y := by
  set u := Y * (toConv φ.toLinearMap - 1)
  have hYΦ : Y * toConv φ.toLinearMap = u + Y := by simp [u, mul_sub]
  have hYx : ∀ z, Y.ofConv z = algebraMap R A (Coalgebra.counit z) - T (u.ofConv z) :=
    ofConv_apply_of_sub_comp_convMul_eq hY
  have hRB : ∀ a b : A, T a * T b = T (T a * b + a * T b - a * b) := fun a b => by
    rw [hT.map_mul_map, neg_one_smul, sub_eq_add_neg]
  rw [mul_sub, mul_one, WithConv.mulTensor_convMul, hYΦ]
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [ofConv_sub, LinearMap.sub_apply, LinearMap.convOne_apply,
    LinearMap.comp_apply, WithConv.mulTensor_apply_tmul, ofConv_add, LinearMap.add_apply]
  rw [hYx x, hYx y]
  set ex := algebraMap R A (Coalgebra.counit x)
  set ey := algebraMap R A (Coalgebra.counit y)
  set a := u.ofConv x
  set b := u.ofConv y
  have harg : (a + (ex - T a)) * (b + (ey - T b)) - (ex - T a) * (ey - T b) =
      ex * b + ey * a - (T a * b + a * T b - a * b) := by ring
  rw [harg, map_sub, map_add, T.map_algebraMap_mul, T.map_algebraMap_mul, ← hRB,
    TensorProduct.counit_tmul, smul_eq_mul, map_mul]
  simp only [ex, ey]
  ring

include hΔ h₀ in
/-- **A solution of Bogoliubov's recursion is multiplicative.** If `Y = 1 - T ∘ (Y * (φ - 1))` for
an algebra map `φ` and a Rota–Baxter operator `T` of weight `-1`, then `Y (x * y) = Y x * Y y`:
`Y ∘ μ` and `Y ⊠ Y` both solve the recursion on `H ⊗ H` for `φ ⊠ φ`, whose solution is unique. -/
private theorem map_mul_of_sub_comp_convMul_eq (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) (x y : H) :
    Y.ofConv (x * y) = Y.ofConv x * Y.ofConv y := by
  obtain ⟨Z, -, hZ⟩ := existsUnique_sub_comp_convMul_eq (G.tensorProduct G)
    (isHomogeneous_comul_tensorProduct G G hΔ hΔ) T 1 _
    (piece_zero_le_ker_mulTensor_sub_one G h₀ φ)
  have h := (hZ _ (convPrecomp_mulCoalgHom_eq φ hY)).trans (hZ _ (mulTensor_eq hT φ hY)).symm
  simpa using congrArg (fun W => W.ofConv (x ⊗ₜ y)) h

/-- The convolution-algebra solution of Bogoliubov's recursion `Y = 1 - T ∘ (Y * (φ - 1))`. -/
private noncomputable def bogoliubovSolution (φ : H →ₐ[R] A) : WithConv (H →ₗ[R] A) :=
  (existsUnique_sub_comp_convMul_eq G hΔ T 1 (toConv φ.toLinearMap - 1)
    (piece_zero_le_ker_sub_one G h₀ φ)).exists.choose

private theorem bogoliubovSolution_spec (φ : H →ₐ[R] A) :
    1 - toConv (T ∘ₗ (bogoliubovSolution G hΔ h₀ (T := T) φ * (toConv φ.toLinearMap - 1)).ofConv) =
      bogoliubovSolution G hΔ h₀ (T := T) φ :=
  (existsUnique_sub_comp_convMul_eq G hΔ T 1 (toConv φ.toLinearMap - 1)
    (piece_zero_le_ker_sub_one G h₀ φ)).exists.choose_spec

/-- The **negative part** `φ₋` of the algebraic Birkhoff decomposition of a character `φ` of a
connected `ℕ`-graded bialgebra with respect to a Rota–Baxter operator `T` of weight `-1`: the
character determined by Bogoliubov's recursion `φ₋ = η ∘ ε - T ∘ (φ₋ * (φ - η ∘ ε))`, that is
`φ₋ x = -T (φ x + ∑ φ₋ x' * φ x'')` on the augmentation ideal, the sum over the reduced
coproduct. In renormalisation, with `T` the pole part, this is the counterterm map. -/
noncomputable def birkhoffNegPart (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) : H →ₐ[R] A :=
  AlgHom.ofLinearMap (bogoliubovSolution G hΔ h₀ (T := T) φ).ofConv
    (map_one_of_sub_comp_convMul_eq φ (bogoliubovSolution_spec G hΔ h₀ φ))
    (map_mul_of_sub_comp_convMul_eq G hΔ h₀ hT φ (bogoliubovSolution_spec G hΔ h₀ φ))

/-- **Bogoliubov's recursion.** The negative part satisfies
`φ₋ = η ∘ ε - T ∘ (φ₋ * (φ - η ∘ ε))` in the convolution algebra. -/
theorem sub_comp_convMul_birkhoffNegPart (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) :
    1 - toConv (T ∘ₗ (toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap *
      (toConv φ.toLinearMap - 1)).ofConv) = toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap := by
  rw [birkhoffNegPart, AlgHom.toLinearMap_ofLinearMap, toConv_ofConv]
  exact bogoliubovSolution_spec G hΔ h₀ φ

/-- The negative part is the only linear map satisfying Bogoliubov's recursion. -/
theorem eq_birkhoffNegPart_of_sub_comp_convMul_eq (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    {Y : WithConv (H →ₗ[R] A)}
    (hY : 1 - toConv (T ∘ₗ (Y * (toConv φ.toLinearMap - 1)).ofConv) = Y) :
    Y = toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap :=
  (existsUnique_sub_comp_convMul_eq G hΔ T 1 (toConv φ.toLinearMap - 1)
    (piece_zero_le_ker_sub_one G h₀ φ)).unique hY (sub_comp_convMul_birkhoffNegPart G hΔ h₀ hT φ)

/-- Bogoliubov's recursion pointwise: `φ₋ x = ε x - T ((φ₋ * (φ - η ∘ ε)) x)`, which on the
augmentation ideal is `φ₋ x = -T (φ x + ∑ φ₋ x' * φ x'')`. -/
theorem birkhoffNegPart_apply (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) (x : H) :
    birkhoffNegPart G hΔ h₀ hT φ x = algebraMap R A (Coalgebra.counit x) -
      T ((toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap *
        (toConv φ.toLinearMap - 1)).ofConv x) := by
  simpa only [ofConv_toConv, AlgHom.toLinearMap_apply] using
    ofConv_apply_of_sub_comp_convMul_eq (sub_comp_convMul_birkhoffNegPart G hΔ h₀ hT φ) x

/-- The negative part sends the augmentation ideal into the range of `T`. -/
theorem birkhoffNegPart_apply_mem_range (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) {x : H}
    (hx : Coalgebra.counit (R := R) x = 0) :
    birkhoffNegPart G hΔ h₀ hT φ x ∈ LinearMap.range T := by
  rw [birkhoffNegPart_apply, hx, map_zero, zero_sub, ← map_neg]
  exact LinearMap.mem_range_self T _

/-- The **positive part** `φ₊ = φ₋ * φ` of the algebraic Birkhoff decomposition, the convolution
product of the negative part with `φ`. In renormalisation, with `T` the pole part, this is the
renormalised character. -/
noncomputable def birkhoffPosPart (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) : H →ₐ[R] A :=
  (toConv (birkhoffNegPart G hΔ h₀ hT φ) * toConv φ).ofConv

/-- The positive part is the convolution product `φ₋ * φ`. -/
theorem toConv_birkhoffPosPart (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) :
    toConv (birkhoffPosPart G hΔ h₀ hT φ).toLinearMap =
      toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap * toConv φ.toLinearMap := by
  rw [birkhoffPosPart]
  exact AlgHom.toLinearMap_convMul _ _

/-- The positive part is the convolution product `φ₋ * φ` in the convolution monoid of
characters. -/
theorem toConv_birkhoffPosPart_algHom (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) :
    toConv (birkhoffPosPart G hΔ h₀ hT φ) = toConv (birkhoffNegPart G hΔ h₀ hT φ) * toConv φ :=
  toConv_ofConv _

/-- The negative part does not depend on the grading used to construct it: it is the unique
solution of Bogoliubov's recursion, which does not mention the grading. -/
theorem birkhoffNegPart_congr_grading (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    (G' : InternalGrading R H ℕ)
    (hΔ' : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) G'.piece
      (G'.tensorProduct G').piece 0)
    (h₀' : G'.piece 0 ≤ 1) :
    birkhoffNegPart G hΔ h₀ hT φ = birkhoffNegPart G' hΔ' h₀' hT φ :=
  AlgHom.toLinearMap_injective (toConv_injective (eq_birkhoffNegPart_of_sub_comp_convMul_eq
    G' hΔ' h₀' hT φ (sub_comp_convMul_birkhoffNegPart G hΔ h₀ hT φ)))

/-- The positive part does not depend on the grading used to construct it. -/
theorem birkhoffPosPart_congr_grading (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A)
    (G' : InternalGrading R H ℕ)
    (hΔ' : TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) G'.piece
      (G'.tensorProduct G').piece 0)
    (h₀' : G'.piece 0 ≤ 1) :
    birkhoffPosPart G hΔ h₀ hT φ = birkhoffPosPart G' hΔ' h₀' hT φ := by
  rw [birkhoffPosPart, birkhoffPosPart, birkhoffNegPart_congr_grading G hΔ h₀ hT φ G' hΔ' h₀']

/-- The positive part is `φ₊ = η ∘ ε + (id - T) ∘ (φ₋ * (φ - η ∘ ε))`. -/
theorem birkhoffPosPart_apply (hT : IsRotaBaxter (-1 : R) T) (φ : H →ₐ[R] A) (x : H) :
    birkhoffPosPart G hΔ h₀ hT φ x = algebraMap R A (Coalgebra.counit x) +
      (LinearMap.id - T : A →ₗ[R] A) ((toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap *
        (toConv φ.toLinearMap - 1)).ofConv x) := by
  have hpos : toConv (birkhoffPosPart G hΔ h₀ hT φ).toLinearMap =
      toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap * (toConv φ.toLinearMap - 1) +
        toConv (birkhoffNegPart G hΔ h₀ hT φ).toLinearMap := by
    rw [toConv_birkhoffPosPart, mul_sub, mul_one, sub_add_cancel]
  have h := congrArg (fun W => W.ofConv x) hpos
  simp only [AlgHom.toLinearMap_apply, ofConv_add, LinearMap.add_apply] at h
  rw [h, birkhoffNegPart_apply, LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- If `T` is idempotent and `T 1 = 0`, the positive part takes values in the kernel of `T`, which
is the range of `id - T`. -/
theorem birkhoffPosPart_apply_mem_ker (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T)
    (hT₁ : T 1 = 0) (φ : H →ₐ[R] A) (x : H) : birkhoffPosPart G hΔ h₀ hT φ x ∈ LinearMap.ker T := by
  simp only [LinearMap.mem_ker, birkhoffPosPart_apply, map_add, map_algebraMap_eq_zero hT₁,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, ← mul_apply_eq_comp T T, hT'.eq, sub_self,
    add_zero]

/-- **Uniqueness of the Birkhoff decomposition.** Let `T` be idempotent with `T 1 = 0`. If
characters `ψ₋` and `ψ₊` satisfy `ψ₊ = ψ₋ * φ`, `ψ₋` sends the augmentation ideal into the range of
`T` and `ψ₊` takes values in the kernel of `T`, then `ψ₋` is the negative part of `φ`. -/
theorem eq_birkhoffNegPart (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T) (hT₁ : T 1 = 0)
    (φ : H →ₐ[R] A) {ψneg ψpos : H →ₐ[R] A}
    (h : toConv ψpos.toLinearMap = toConv ψneg.toLinearMap * toConv φ.toLinearMap)
    (hneg : ∀ x, Coalgebra.counit (R := R) x = 0 → ψneg x ∈ LinearMap.range T)
    (hpos : ∀ x, ψpos x ∈ LinearMap.ker T) : ψneg = birkhoffNegPart G hΔ h₀ hT φ := by
  refine AlgHom.toLinearMap_injective (toConv_injective
    (eq_birkhoffNegPart_of_sub_comp_convMul_eq G hΔ h₀ hT φ ?_))
  -- `ψ₋` solves Bogoliubov's recursion: `T ∘ (ψ₋ * (φ - 1)) = T ∘ (ψ₊ - ψ₋) = ψ₋ - η ∘ ε`.
  have hconv : toConv ψneg.toLinearMap * (toConv φ.toLinearMap - 1) =
      toConv ψpos.toLinearMap - toConv ψneg.toLinearMap := by
    rw [mul_sub, mul_one, h]
  refine ofConv_injective (LinearMap.ext fun x => ?_)
  have hy : ψneg (x - algebraMap R H (Coalgebra.counit x)) ∈ LinearMap.range T :=
    hneg _ (by simp)
  simp only [LinearMap.IsIdempotentElem.mem_range_iff hT', map_sub, AlgHom.commutes,
    map_algebraMap_eq_zero hT₁, sub_zero] at hy
  simp [hconv, LinearMap.mem_ker.mp (hpos x), hy, Algebra.algebraMap_eq_smul_one]

/-- **Uniqueness of the Birkhoff decomposition**, positive part. Under the hypotheses of
`eq_birkhoffNegPart`, `ψ₊` is the positive part of `φ`. -/
theorem eq_birkhoffPosPart (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T) (hT₁ : T 1 = 0)
    (φ : H →ₐ[R] A) {ψneg ψpos : H →ₐ[R] A}
    (h : toConv ψpos.toLinearMap = toConv ψneg.toLinearMap * toConv φ.toLinearMap)
    (hneg : ∀ x, Coalgebra.counit (R := R) x = 0 → ψneg x ∈ LinearMap.range T)
    (hpos : ∀ x, ψpos x ∈ LinearMap.ker T) : ψpos = birkhoffPosPart G hΔ h₀ hT φ := by
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  rw [h, toConv_birkhoffPosPart, eq_birkhoffNegPart G hΔ h₀ hT hT' hT₁ φ h hneg hpos]

include hΔ h₀ in
/-- **The algebraic Birkhoff decomposition** (Connes–Kreimer). Let `H` be a connected `ℕ`-graded
bialgebra, `A` a commutative algebra and `T` an idempotent Rota–Baxter operator of weight `-1` on
`A` with `T 1 = 0`. Every character `φ : H →ₐ[R] A` factors uniquely as `φ₊ = φ₋ * φ` in the
convolution monoid, with characters `φ₋` sending the augmentation ideal into `T(A)` and `φ₊` taking
values in `ker T = (id - T)(A)`. The pair is `(birkhoffNegPart, birkhoffPosPart)`. -/
theorem existsUnique_birkhoff (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T)
    (hT₁ : T 1 = 0) (φ : H →ₐ[R] A) :
    ∃! ψ : (H →ₐ[R] A) × (H →ₐ[R] A),
      toConv ψ.2.toLinearMap = toConv ψ.1.toLinearMap * toConv φ.toLinearMap ∧
        (∀ x, Coalgebra.counit (R := R) x = 0 → ψ.1 x ∈ LinearMap.range T) ∧
          ∀ x, ψ.2 x ∈ LinearMap.ker T :=
  ⟨(birkhoffNegPart G hΔ h₀ hT φ, birkhoffPosPart G hΔ h₀ hT φ),
    ⟨toConv_birkhoffPosPart G hΔ h₀ hT φ, fun _ => birkhoffNegPart_apply_mem_range G hΔ h₀ hT φ,
      birkhoffPosPart_apply_mem_ker G hΔ h₀ hT hT' hT₁ φ⟩,
    fun _ ⟨h, hneg, hpos⟩ => Prod.ext (eq_birkhoffNegPart G hΔ h₀ hT hT' hT₁ φ h hneg hpos)
      (eq_birkhoffPosPart G hΔ h₀ hT hT' hT₁ φ h hneg hpos)⟩

end Birkhoff

end EpsilonEridani
