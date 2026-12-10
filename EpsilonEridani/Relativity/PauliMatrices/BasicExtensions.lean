/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The spatial Pauli matrices: the sum of their squares and the Pauli vector `a · σ`

Each Pauli matrix squares to the identity (`PauliMatrix.pauliMatrix_mul_self`), so the three
spatial Pauli matrices `σ1, σ2, σ3`, which are `pauliMatrix (Sum.inr i)` for `i = 0, 1, 2`,
satisfy `σ1 σ1 + σ2 σ2 + σ3 σ3 = 3`. This is the matrix form of the Casimir of the fundamental
representation of `su(2)`: the spin operators `σᵢ / 2` give `s (s + 1) = 3/4` for `s = 1/2`.

For a real three-vector `a`, the matrix `a · σ = PauliMatrix.vectorMatrix a` is real-linear in
`a` (`vectorMatrix_add`, `vectorMatrix_smul`, `vectorMatrix_zero`, `vectorMatrix_neg`,
`vectorMatrix_sub`), Hermitian and traceless. Acting on `ℂ² = EuclideanSpace ℂ (Fin 2)` through
`Matrix.toEuclideanLin`, it is a self-adjoint operator that squares to `(a · a) 1` and whose
commutators are those of `PauliMatrix.vectorMatrix_commutator`. Its tensor square
`(a · σ) ⊗ (a · σ)` on `ℂ² ⊗ ℂ²` satisfies
`((a · σ) ⊗ (a · σ)) P₁₂ = (a · σ) ⊗ (a · σ) + (a · a) (1 - P₁₂)`, where `P₁₂` exchanges the two
factors. Equivalently, `(a · σ) ⊗ (a · σ)` acts by `-(a · a)` on the antisymmetric part of
`ℂ² ⊗ ℂ²`: on the spin singlet of two spin-`1/2` particles the two spin projections along any axis
are opposite.

## Main results

* `PauliMatrix.sum_pauliMatrix_inr_mul_self`: `σ1 σ1 + σ2 σ2 + σ3 σ3 = 3`.
* `PauliMatrix.vectorMatrix_add`, `PauliMatrix.vectorMatrix_smul`: `a · σ` is real-linear in `a`.
* `PauliMatrix.conjTranspose_vectorMatrix`, `PauliMatrix.trace_vectorMatrix`: `a · σ` is
  Hermitian and traceless.
* `PauliMatrix.isSelfAdjoint_toEuclideanLin_vectorMatrix`,
  `PauliMatrix.trace_toEuclideanLin_vectorMatrix`: the operator `a · σ` on `ℂ²` is self-adjoint
  and traceless.
* `PauliMatrix.toEuclideanLin_vectorMatrix_mul_self`: `(a · σ)(a · σ) = (a · a) 1` on `ℂ²`.
* `PauliMatrix.toEuclideanLin_vectorMatrix_commutator`:
  `(a · σ)(b · σ) - (b · σ)(a · σ) = 2 i (a × b) · σ` on `ℂ²`.
* `PauliMatrix.tensorProductMap_toEuclideanLin_vectorMatrix_mul_comm`:
  `((a · σ) ⊗ (a · σ)) P₁₂ = (a · σ) ⊗ (a · σ) + (a · a) (1 - P₁₂)` on `ℂ² ⊗ ℂ²`.
-/

@[expose] public section

namespace PauliMatrix

/-- The sum of the squares of the three spatial Pauli matrices: `σ1 σ1 + σ2 σ2 + σ3 σ3 = 3`. -/
theorem sum_pauliMatrix_inr_mul_self :
    ∑ i : Fin 3, pauliMatrix (Sum.inr i) * pauliMatrix (Sum.inr i) = (3 : ℂ) • 1 := by
  simp only [pauliMatrix_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-! ### The Pauli vector `a · σ` -/

open Matrix

/-- The Pauli vector of the zero vector is zero. -/
@[simp]
theorem vectorMatrix_zero : vectorMatrix 0 = 0 := by
  simp [vectorMatrix]

/-- The Pauli vector is additive: `(a + b) · σ = a · σ + b · σ`. -/
@[simp]
theorem vectorMatrix_add (a b : Fin 3 → ℝ) :
    vectorMatrix (a + b) = vectorMatrix a + vectorMatrix b := by
  simp only [vectorMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- The Pauli vector is homogeneous over `ℝ`: `(c a) · σ = c (a · σ)`. -/
@[simp]
theorem vectorMatrix_smul (c : ℝ) (a : Fin 3 → ℝ) :
    vectorMatrix (c • a) = (c : ℂ) • vectorMatrix a := by
  simp only [vectorMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- The Pauli vector of `-a` is `-(a · σ)`. -/
@[simp]
theorem vectorMatrix_neg (a : Fin 3 → ℝ) : vectorMatrix (-a) = -vectorMatrix a := by
  rw [← neg_one_smul ℝ a, vectorMatrix_smul, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul]

/-- The Pauli vector of `a - b` is `a · σ - b · σ`. -/
@[simp]
theorem vectorMatrix_sub (a b : Fin 3 → ℝ) :
    vectorMatrix (a - b) = vectorMatrix a - vectorMatrix b := by
  rw [sub_eq_add_neg, vectorMatrix_add, vectorMatrix_neg, ← sub_eq_add_neg]

/-- The Pauli vector `a · σ` is Hermitian. -/
@[simp]
theorem conjTranspose_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a)ᴴ = vectorMatrix a := by
  simp [vectorMatrix, Matrix.conjTranspose_sum, pauliMatrix_selfAdjoint]

/-- The Pauli vector `a · σ` is traceless. -/
@[simp]
theorem trace_vectorMatrix (a : Fin 3 → ℝ) : Matrix.trace (vectorMatrix a) = 0 := by
  simp [vectorMatrix, Fin.sum_univ_three]

/-- The operator `a · σ` on `ℂ²` is self-adjoint. -/
theorem isSelfAdjoint_toEuclideanLin_vectorMatrix (a : Fin 3 → ℝ) :
    IsSelfAdjoint (toEuclideanLin (vectorMatrix a)) := by
  rw [LinearMap.isSelfAdjoint_iff', ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_vectorMatrix]

/-- The operator `a · σ` on `ℂ²` is traceless. -/
@[simp]
theorem trace_toEuclideanLin_vectorMatrix (a : Fin 3 → ℝ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) (toEuclideanLin (vectorMatrix a)) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, trace_vectorMatrix]

/-- The square of `a · σ` acting on `ℂ²` is `(a · a) 1`: the operator form of
`PauliMatrix.vectorMatrix_sq`. -/
theorem toEuclideanLin_vectorMatrix_mul_self (a : Fin 3 → ℝ) :
    toEuclideanLin (vectorMatrix a) * toEuclideanLin (vectorMatrix a) =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  rw [Module.End.mul_eq_comp, ← toLpLin_mul_same, vectorMatrix_sq, ← Complex.coe_smul,
    map_smul, toLpLin_one, ← Module.End.one_eq_id]
  simp [dotProduct, pow_two]

/-- The commutator of `a · σ` and `b · σ` acting on `ℂ²` is `2 i (a × b) · σ`: the operator form
of `PauliMatrix.vectorMatrix_commutator`. -/
theorem toEuclideanLin_vectorMatrix_commutator (a b : Fin 3 → ℝ) :
    toEuclideanLin (vectorMatrix a) * toEuclideanLin (vectorMatrix b) -
        toEuclideanLin (vectorMatrix b) * toEuclideanLin (vectorMatrix a) =
      (2 * Complex.I) • toEuclideanLin (vectorMatrix (a ⨯₃ b)) := by
  simp only [Module.End.mul_eq_comp, ← toLpLin_mul_same, ← map_sub, vectorMatrix_commutator,
    map_smul]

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
  -- polynomial identity in the components of `a`, which holds in its real and imaginary parts.
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  apply (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)).injective
  simp only [LinearMap.toMatrix_mul, map_add, map_smul, map_sub, LinearMap.toMatrix_one,
    TensorProduct.toMatrix_comm, TensorProduct.toMatrix_map, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin, b]
  ext ⟨α, α'⟩ ⟨β, β'⟩
  fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, vectorMatrix, Fin.sum_univ_three, pauliMatrix,
      dotProduct, Matrix.one_apply, Complex.ext_iff] <;> grind

end PauliMatrix
