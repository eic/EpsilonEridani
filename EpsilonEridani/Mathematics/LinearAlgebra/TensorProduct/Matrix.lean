/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tensor products of matrices acting on Euclidean spaces

A matrix `A` acts on `EuclideanSpace 𝕜 n` through `Matrix.toEuclideanLin`, and its matrix in the
standard basis `EuclideanSpace.basisFun` is `A` again. For two such operators the matrix of their
tensor product `TensorProduct.map (toEuclideanLin A) (toEuclideanLin B)` in the product of the
standard bases is therefore the Kronecker product `A ⊗ₖ B` (`TensorProduct.toMatrix_map`). This
is the form in which identities between operators on `𝕜ᵐ ⊗ 𝕜ⁿ`, such as the exchange identities of
the Pauli matrices on `ℂ² ⊗ ℂ²`, reduce to entrywise identities between matrices.

## Main results

* `TensorProduct.toMatrix_map_toEuclideanLin`: the matrix of
  `TensorProduct.map (toEuclideanLin A) (toEuclideanLin B)` in the product of the standard bases
  is `A ⊗ₖ B`.
-/

public section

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
