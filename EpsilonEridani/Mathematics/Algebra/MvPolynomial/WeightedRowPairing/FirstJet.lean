/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Algebra.MvPolynomial.WeightedRowPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.FirstJet
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# First jet of a weighted row pairing

When both weighted row sums vanish at the supplied weights, their pairing has zero
first jet. This makes the completed-square correction vanish to first order at a stationary
routing.
-/

public section

open Finset MvPolynomial
open scoped TensorProduct
open TrivSqZeroExt

namespace Matrix

variable {κ β ι M : Type*} [Fintype κ] [AddCommMonoid M]

/-- If the weighted sums for rows `i` and `j` of `A` vanish, the row pairing has zero value
and zero first parameter derivatives at those weights. -/
theorem jetAlgebra_weightedRowPairingPolynomial_eq_zero {R : Type*} [CommSemiring R]
    [Module R M] [DecidableEq β]
    (A : Matrix ι κ R)
    (label : κ → β) (B : LinearMap.BilinForm R M) (q : κ → M) (x : β → R)
    (i j : ι) (hi : ∑ e, (A i e * x (label e) : R) • q e = 0)
    (hj : ∑ e, (A j e * x (label e) : R) • q e = 0) :
    TauCeti.jetAlgebra x (A.weightedRowPairingPolynomial label B q i j) = 0 := by
  classical
  let J := TrivSqZeroExt R (β → R)
  let v (k : ι) (e : κ) := A k e • q e
  have hconst (k : ι) (hk : ∑ e, (A k e * x (label e) : R) • q e = 0) :
      ∑ e : κ, (inl (x (label e)) : J) ⊗ₜ[R] v k e = 0 := by
    have hinl (e : κ) : (inl (x (label e)) : J) ⊗ₜ[R] v k e =
        (1 : J) ⊗ₜ[R] (x (label e) • v k e) := by
      rw [← TrivSqZeroExt.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    have hz : ∑ e : κ, x (label e) • v k e = 0 := by
      simpa only [v, smul_smul, mul_comm (x _)] using hk
    simp only [hinl, ← TensorProduct.tmul_sum, hz, TensorProduct.tmul_zero]
  have hrow (k : ι) (hk : ∑ e, (A k e * x (label e) : R) • q e = 0) :
      ∑ e : κ, (TauCeti.jetAlgebra x (X (label e)) : J) ⊗ₜ[R] v k e =
        ∑ e : κ, (inr (Pi.single (label e) 1) : J) ⊗ₜ[R] v k e := by
    simp only [TauCeti.jetAlgebra_X, TensorProduct.add_tmul, sum_add_distrib, hconst k hk, zero_add]
  rw [weightedRowPairingPolynomial_def,
    ← LinearMap.BilinForm.baseChange_rTensor_rTensor (TauCeti.jetAlgebra x)]
  have hmap (k : ι) :
      ((TauCeti.jetAlgebra x).toLinearMap.rTensor M)
          (∑ e : κ, X (label e) ⊗ₜ[R] v k e) =
        ∑ e : κ, (TauCeti.jetAlgebra x (X (label e)) : J) ⊗ₜ[R] v k e := by
    simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
  rw [hmap i, hmap j, hrow i hi, hrow j hj]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.baseChange_tmul,
    TrivSqZeroExt.inr_mul_inr, smul_zero, sum_const_zero]

end Matrix
