/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Weighted matrix-row pairing polynomials

Pairing two weighted sums determined by rows of a coefficient matrix gives a polynomial in the
column weights. The label map assigns a polynomial variable to each column. In the Symanzik
completed square, these polynomials pair weighted cycle sums for contraction with the loop-matrix
adjugate. The proofs use TauCeti's bilinear finite-sum and base-change identities.
-/

public section

open Finset MvPolynomial
open scoped TensorProduct

namespace Matrix

variable {κ β ι M : Type*} [Fintype κ] [AddCommMonoid M]

variable {R : Type*} [CommSemiring R] [Module R M]

/-- Pair the weighted momentum sums for rows `i` and `j` of the coefficient matrix `A`
using a bilinear form, with column weights treated as polynomial variables via `label`. -/
noncomputable def weightedRowPairingPolynomial (A : Matrix ι κ R)
    (label : κ → β) (B : LinearMap.BilinForm R M) (q : κ → M) (i j : ι) :
    MvPolynomial β R :=
  B.baseChange (MvPolynomial β R)
    (∑ e : κ, X (label e) ⊗ₜ[R] (A i e • q e))
    (∑ e : κ, X (label e) ⊗ₜ[R] (A j e • q e))

/-- The weighted row pairing is the base-changed bilinear form applied to the two tensor sums. -/
theorem weightedRowPairingPolynomial_def (A : Matrix ι κ R)
    (label : κ → β) (B : LinearMap.BilinForm R M) (q : κ → M) (i j : ι) :
    A.weightedRowPairingPolynomial label B q i j =
      B.baseChange (MvPolynomial β R)
        (∑ e : κ, X (label e) ⊗ₜ[R] (A i e • q e))
        (∑ e : κ, X (label e) ⊗ₜ[R] (A j e • q e)) := by
  unfold weightedRowPairingPolynomial
  rfl

/-- The row-pairing polynomial is a sum over all pairs of columns, with each pair contributing
the product of its two labeled variables times the bilinear pairing of the scaled vectors. -/
theorem weightedRowPairingPolynomial_eq_sum (A : Matrix ι κ R)
    (label : κ → β) (B : LinearMap.BilinForm R M) (q : κ → M) (i j : ι) :
    A.weightedRowPairingPolynomial label B q i j =
      ∑ e, ∑ f, C (B (A i e • q e) (A j f • q f)) * X (label e) * X (label f) := by
  have hrow (k : ι) : (∑ e : κ, X (label e) ⊗ₜ[R] (A k e • q e)) =
      ∑ e : κ, X (label e) • ((1 : MvPolynomial β R) ⊗ₜ[R] (A k e • q e)) :=
    sum_congr rfl fun e _ => TensorProduct.tmul_eq_smul_one_tmul _ _
  rw [weightedRowPairingPolynomial_def, hrow i, hrow j, LinearMap.apply_sum_smul_sum_smul]
  simp only [LinearMap.BilinForm.baseChange_one_tmul_one_tmul,
    MvPolynomial.algebraMap_eq, smul_eq_mul]
  exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ac_rfl

/-- An algebra homomorphism sends the row-pairing polynomial to the pairing of the two
tensor sums with each labeled variable mapped by the homomorphism. -/
theorem map_weightedRowPairingPolynomial (A : Matrix ι κ R)
    {S : Type*} [CommSemiring S] [Algebra R S] (f : MvPolynomial β R →ₐ[R] S)
    (label : κ → β) (B : LinearMap.BilinForm R M) (q : κ → M) (i j : ι) :
    f (A.weightedRowPairingPolynomial label B q i j) =
      B.baseChange S
        (∑ e : κ, f (X (label e)) ⊗ₜ[R] (A i e • q e))
        (∑ e : κ, f (X (label e)) ⊗ₜ[R] (A j e • q e)) := by
  rw [weightedRowPairingPolynomial_def, ← LinearMap.BilinForm.baseChange_rTensor_rTensor f]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]

/-- Evaluating the row-pairing polynomial pairs the weighted row sums at the supplied weights. -/
@[simp]
theorem eval_weightedRowPairingPolynomial (A : Matrix ι κ R)
    (label : κ → β) (B : LinearMap.BilinForm R M) (q : κ → M) (x : β → R) (i j : ι) :
    eval x (A.weightedRowPairingPolynomial label B q i j) =
      B (∑ e, (A i e * x (label e) : R) • q e)
        (∑ e, (A j e * x (label e) : R) • q e) := by
  rw [← MvPolynomial.aeval_eq_eval, map_weightedRowPairingPolynomial,
    LinearMap.BilinForm.baseChange_self_apply]
  simp only [map_sum, aeval_X,
    TensorProduct.lid_tmul, smul_smul, mul_comm (x _)]

end Matrix
