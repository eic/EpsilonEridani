/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# `EuclideanSpace` in coordinates: the inner product and tensor products of matrices

Mathlib puts the `L²` inner product space structure on finite products of inner product spaces in
`Mathlib.Analysis.InnerProductSpace.PiL2`: the inner product of `EuclideanSpace 𝕜 ι` is the sum
`∑ i, ⟪x i, y i⟫` of the componentwise inner products (`PiLp.inner_apply`). Over the reals the
conjugations vanish, so the inner product of `EuclideanSpace ℝ ι` is the plain sum of products
of components. This file records that coordinate form, in which the plane
`EuclideanSpace ℝ (Fin 2)` is used as the transverse plane of scattering kinematics.

A matrix `A` acts on `EuclideanSpace 𝕜 n` through `Matrix.toEuclideanLin`, and its matrix in the
standard basis `EuclideanSpace.basisFun` is `A` again. For two such operators the matrix of their
tensor product `TensorProduct.map (toEuclideanLin A) (toEuclideanLin B)` in the product of the
standard bases is therefore the Kronecker product `A ⊗ₖ B` (`TensorProduct.toMatrix_map`). This
is the form in which identities between operators on `𝕜ᵐ ⊗ 𝕜ⁿ`, such as the exchange identities of
the Pauli matrices on `ℂ² ⊗ ℂ²`, reduce to entrywise identities between matrices.

## Main statements

* `EuclideanSpace.real_inner_eq_sum`: the inner product of `EuclideanSpace ℝ ι` in coordinates,
  `∑ i, u i * v i`.
* `TensorProduct.toMatrix_map_toEuclideanLin`: the matrix of
  `TensorProduct.map (toEuclideanLin A) (toEuclideanLin B)` in the product of the standard bases
  is `A ⊗ₖ B`.
-/

@[expose] public section

namespace EuclideanSpace

/-- The inner product of `EuclideanSpace ℝ ι` in coordinates: `∑ i, u i * v i`. -/
theorem real_inner_eq_sum {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    inner ℝ u v = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

end EuclideanSpace

namespace TensorProduct

open Matrix
open scoped Kronecker

variable {𝕜 : Type*} [RCLike 𝕜] {m m' n n' : Type*} [Fintype m] [Fintype m'] [DecidableEq m']
  [Fintype n] [Fintype n'] [DecidableEq n']

/-- The matrix of the tensor product of `toEuclideanLin A` and `toEuclideanLin B`, in the products
of the standard bases of the Euclidean spaces, is the Kronecker product `A ⊗ₖ B`. -/
theorem toMatrix_map_toEuclideanLin (A : Matrix m m' 𝕜) (B : Matrix n n' 𝕜) :
    LinearMap.toMatrix
        ((EuclideanSpace.basisFun m' 𝕜).toBasis.tensorProduct
          (EuclideanSpace.basisFun n' 𝕜).toBasis)
        ((EuclideanSpace.basisFun m 𝕜).toBasis.tensorProduct
          (EuclideanSpace.basisFun n 𝕜).toBasis)
        (map (toEuclideanLin A) (toEuclideanLin B)) = A ⊗ₖ B := by
  simp only [toMatrix_map, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

end TensorProduct
