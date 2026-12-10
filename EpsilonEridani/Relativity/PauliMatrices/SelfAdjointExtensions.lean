/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import PhyslibAlpha.Relativity.PauliMatrices.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Matrix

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
`EpsilonEridani.QuantumMechanics.AngularMomentum.SpinHalfExtensions`).

For a real three-vector `a`, the operator `a · σ = PauliMatrix.vectorMatrix a` squares to
`(a · a) 1` on `ℂ²`, and its tensor square `(a · σ) ⊗ (a · σ)` satisfies
`((a · σ) ⊗ (a · σ)) P₁₂ = (a · σ) ⊗ (a · σ) + (a · a) (1 - P₁₂)`. Equivalently,
`(a · σ) ⊗ (a · σ)` acts by `-(a · a)` on the antisymmetric part of `ℂ² ⊗ ℂ²`: on the spin
singlet of two spin-`1/2` particles the two spin projections along any axis are opposite.

## Main results

* `PauliMatrix.sum_pauliMatrix_inr_apply_mul_pauliMatrix_inr_apply`: the completeness relation of
  the spatial Pauli matrices.
* `PauliMatrix.sum_tensorProductMap_toEuclideanLin_pauliMatrix_inr`: the exchange identity
  `Σᵢ σᵢ ⊗ σᵢ = 2 P₁₂ - 1` on `ℂ² ⊗ ℂ²`.
* `PauliMatrix.toEuclideanLin_vectorMatrix_mul_self`: `(a · σ)(a · σ) = (a · a) 1` on `ℂ²`.
* `PauliMatrix.tensorProductMap_toEuclideanLin_vectorMatrix_mul_comm`:
  `((a · σ) ⊗ (a · σ)) P₁₂ = (a · σ) ⊗ (a · σ) + (a · a) (1 - P₁₂)` on `ℂ² ⊗ ℂ²`.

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
    TensorProduct.toMatrix_map, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, b]
  ext ⟨α, α'⟩ ⟨β, β'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply,
    sum_pauliMatrix_inr_apply_mul_pauliMatrix_inr_apply, Matrix.sub_apply, Matrix.smul_apply,
    submatrix_apply, Matrix.one_apply, Prod.swap_prod_mk, id, Prod.mk.injEq, smul_eq_mul]
  grind

open Matrix in
/-- The square of `a · σ` acting on `ℂ²` is `(a · a) 1`: the operator form of
`PauliMatrix.vectorMatrix_sq`. -/
theorem toEuclideanLin_vectorMatrix_mul_self (a : Fin 3 → ℝ) :
    toEuclideanLin (vectorMatrix a) * toEuclideanLin (vectorMatrix a) =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  rw [Module.End.mul_eq_comp, ← toLpLin_mul_same, vectorMatrix_sq, ← Complex.coe_smul,
    map_smul, toLpLin_one, ← Module.End.one_eq_id]
  simp [dotProduct, pow_two]

open Matrix in
/-- The tensor square of `a · σ` followed by the exchange `P₁₂` of the two factors of `ℂ² ⊗ ℂ²`:
`((a · σ) ⊗ (a · σ)) P₁₂ = (a · σ) ⊗ (a · σ) + (a · a) (1 - P₁₂)`. Equivalently,
`(a · σ) ⊗ (a · σ)` acts by `-(a · a)` on the antisymmetric part `(1 - P₁₂) / 2`. -/
theorem tensorProductMap_toEuclideanLin_vectorMatrix_mul_comm (a : Fin 3 → ℝ) :
    TensorProduct.map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) *
        (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).toLinearMap =
      TensorProduct.map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix a)) +
        ((a ⬝ᵥ a : ℝ) : ℂ) • (1 - (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace ℂ (Fin 2))).toLinearMap) := by
  -- Compare the matrices of both sides in the product basis `eₐ ⊗ e_b`: each entry is a
  -- polynomial identity in the components of `a`.
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  apply (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)).injective
  simp only [LinearMap.toMatrix_mul, map_add, map_smul, map_sub, LinearMap.toMatrix_one,
    TensorProduct.toMatrix_comm, TensorProduct.toMatrix_map, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin, b]
  ext ⟨α, α'⟩ ⟨β, β'⟩
  fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, vectorMatrix, Fin.sum_univ_three, pauliMatrix,
      dotProduct, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq]

end PauliMatrix
