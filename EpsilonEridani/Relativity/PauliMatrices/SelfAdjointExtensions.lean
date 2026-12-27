/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.Relativity.PauliMatrices.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Module
import Physlib.Relativity.PauliMatrices.SelfAdjoint
import EpsilonEridani.Mathematics.InnerProductSpace.PiL2
import EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.Symmetrizer.Basic
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions

/-!
# The spatial Pauli matrices: completeness and the exchange identity

The three spatial Pauli matrices `σ1, σ2, σ3`, which are `pauliMatrix (Sum.inr i)` for
`i = 0, 1, 2`, satisfy the completeness relation

`Σᵢ (σᵢ)_{αβ} (σᵢ)_{α'β'} = 2 δ_{α'β} δ_{β'α} - δ_{αβ} δ_{α'β'}`,

which is the Fierz relation `PauliMatrix.sum_pauliLower_mul_pauliLower` of PhyslibAlpha, stated
in the module this file extends, with the `σ0 ⊗ σ0` term split off. Physlib's tensor-tree
formalism states the Lorentz-covariant form of the same relation as
`PauliMatrix.pauliCo_contr_pauliContr`.

On the tensor square `ℂ² ⊗ ℂ²` of `ℂ² = EuclideanSpace ℂ (Fin 2)`, on which the Pauli matrices act
through `Matrix.toEuclideanLin`, the completeness relation is the exchange identity
`σ(1) · σ(2) = Σᵢ σᵢ ⊗ σᵢ = 2 P₁₂ - 1`, where `P₁₂ = TensorProduct.comm` exchanges the two tensor
factors. For two spin-`1/2` systems it gives the scalar product `S(1) · S(2) = (2 P₁₂ - 1) / 4` of
their spins (`PhyslibAlpha.Sl2.AngularMomentumRepresentation.dot_pauliSpinHalf_pauliSpinHalf`, in
`EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.HalfExtensions`).

For a real three-vector `a`, the tensor square `(a · σ) ⊗ (a · σ)` acts on the antisymmetric part
of `ℂ² ⊗ ℂ²` by `det (a · σ) = -(a · a)`: `((a · σ) ⊗ (a · σ)) (1 - P₁₂) = -(a · a) (1 - P₁₂)`.
On the spin singlet of two spin-`1/2` particles the two spin projections along any axis are
therefore opposite.

## Main results

* `PauliMatrix.sum_pauliMatrix_inr_apply_mul_pauliMatrix_inr_apply`: the completeness relation of
  the spatial Pauli matrices.
* `PauliMatrix.sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr`: the exchange identity
  `Σᵢ σᵢ ⊗ σᵢ = 2 P₁₂ - 1` on `ℂ² ⊗ ℂ²`.
* `PauliMatrix.tensorProductMap_toEuclideanLin_vectorMatrix_mul_one_sub_comm`:
  `((a · σ) ⊗ (a · σ)) (1 - P₁₂) = -(a · a) (1 - P₁₂)` on `ℂ² ⊗ ℂ²`.
* `PauliMatrix.linearMap_ext`, `PauliMatrix.linearMap_ext_spinDensity`: a linear map on the `2 × 2`
  matrices is determined by its values on the Pauli matrices, and by its values on the spin-density
  matrices `½ (1 + a · σ)`.

## References

* P. A. M. Dirac, *Quantum mechanics of many-electron systems*, Proc. R. Soc. Lond. A 123 (1929)
  714.
-/

@[expose] public section

namespace PauliMatrix

/-- The completeness relation of the spatial Pauli matrices:
`Σᵢ (σᵢ)_{αβ} (σᵢ)_{α'β'} = 2 δ_{α'β} δ_{β'α} - δ_{αβ} δ_{α'β'}`. -/
theorem sum_pauliMatrix_inr_apply_mul_pauliMatrix_inr_apply (α α' β β' : Fin 2) :
    ∑ i : Fin 3, pauliMatrix (Sum.inr i) α β * pauliMatrix (Sum.inr i) α' β' =
      2 * ((if α' = β then 1 else 0) * (if β' = α then 1 else 0)) -
        (if α = β then 1 else 0) * (if α' = β' then 1 else 0) := by
  -- This is the Fierz relation `sum_pauliLower_mul_pauliLower α' β' β α`, whose summand is
  -- `(σ_μ)_{αβ} (σ_μ)_{α'β'}` up to the sign `η_μμ² = 1`, with the `μ = 0` term
  -- `(σ₀)_{αβ} (σ₀)_{α'β'} = δ_{αβ} δ_{α'β'}` split off.
  have hη : ∀ μ, pauliLower μ α β * pauliLower μ α' β' =
      pauliMatrix μ α β * pauliMatrix μ α' β' := by
    rintro (μ | μ) <;> fin_cases μ <;> simp [pauliLower_eq_smul, minkowskiMatrixZ]
  have h := sum_pauliLower_mul_pauliLower α' β' β α
  rw [Finset.sum_congr rfl fun μ _ ↦ hη μ, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Fin.default_eq_zero, pauliMatrix_inl_zero_eq_one, Matrix.one_apply,
    Matrix.one_apply] at h
  linear_combination h

open Matrix in
/-- The exchange identity of the spatial Pauli matrices: on `ℂ² ⊗ ℂ²`,
`Σᵢ σᵢ ⊗ σᵢ = 2 P₁₂ - 1`, where `P₁₂` exchanges the two tensor factors. -/
theorem sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr :
    ∑ i : Fin 3, TensorProduct.map (toEuclideanLin (pauliMatrix (Sum.inr i)))
      (toEuclideanLin (pauliMatrix (Sum.inr i))) =
      (2 : ℂ) • (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2))).toLinearMap - 1 := by
  -- Compare the matrices of both sides in the product basis `eₐ ⊗ e_b`.
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  apply (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)).injective
  simp only [map_sum, map_sub, map_smul, LinearMap.toMatrix_one, TensorProduct.toMatrix_comm,
    b, TensorProduct.toMatrix_map_toEuclideanLin]
  ext ⟨α, α'⟩ ⟨β, β'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply,
    sum_pauliMatrix_inr_apply_mul_pauliMatrix_inr_apply, Matrix.sub_apply, Matrix.smul_apply,
    submatrix_apply, Matrix.one_apply, Prod.swap_prod_mk, id, Prod.mk.injEq, smul_eq_mul]
  grind

open Matrix in
/-- On the antisymmetric part of `ℂ² ⊗ ℂ²` the tensor square of `a · σ` acts by its determinant
`-(a · a)`: `((a · σ) ⊗ (a · σ)) (1 - P₁₂) = -(a · a) (1 - P₁₂)`, where `P₁₂` exchanges the two
tensor factors. On the spin singlet the two spin projections along any axis are opposite. -/
theorem tensorProductMap_toEuclideanLin_vectorMatrix_mul_one_sub_comm (a : Fin 3 → ℝ) :
    TensorProduct.map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) *
        (1 - (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace ℂ (Fin 2))).toLinearMap) =
      -((a ⬝ᵥ a : ℝ) : ℂ) • (1 - (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2))).toLinearMap) := by
  rw [TensorProduct.map_self_mul_one_sub_comm finrank_euclideanSpace_fin, LinearMap.det_toLpLin,
    det_vectorMatrix]

open scoped ComplexStarModule in
/-- A linear map on the `2 × 2` matrices is determined by its values on the Pauli matrices. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module ℂ V]
    {φ φ' : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] V}
    (h : ∀ μ, φ (pauliMatrix μ) = φ' (pauliMatrix μ)) : φ = φ' := by
  have hsa (A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : φ A = φ' A := by
    rw [← sum_pauliCoeff A]
    simp only [AddSubgroup.val_finsetSum, selfAdjoint.val_smul, pauliSelfAdjoint, map_sum,
      LinearMap.map_smul_of_tower, h]
  ext1 M
  rw [← realPart_add_I_smul_imaginaryPart M, map_add, map_smul, hsa, hsa, map_add, map_smul]

/-- A linear map on the `2 × 2` matrices is determined by its values on the spin-density matrices
`½ (1 + a · σ)`. -/
theorem linearMap_ext_spinDensity {V : Type*} [AddCommGroup V] [Module ℂ V]
    {φ φ' : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] V}
    (h : ∀ a, φ ((1 / 2 : ℂ) • (1 + vectorMatrix a)) = φ' ((1 / 2 : ℂ) • (1 + vectorMatrix a))) :
    φ = φ' := by
  have h' (a : Fin 3 → ℝ) : φ 1 + φ (vectorMatrix a) = φ' 1 + φ' (vectorMatrix a) := by
    have := h a
    simp only [map_smul, map_add] at this
    exact (smul_right_injective V (by norm_num : (1 / 2 : ℂ) ≠ 0)) this
  have h1 : φ 1 = φ' 1 := by simpa [vectorMatrix] using h' 0
  refine linearMap_ext fun μ => ?_
  rcases μ with μ | i
  · rw [Subsingleton.elim μ 0, pauliMatrix_inl_zero_eq_one, h1]
  · have := h' (Pi.single i 1)
    rw [h1, add_right_inj] at this
    simpa [vectorMatrix, Pi.single_apply] using this

end PauliMatrix
