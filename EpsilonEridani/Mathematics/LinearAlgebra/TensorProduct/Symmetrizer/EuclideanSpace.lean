/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.Symmetrizer.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The symmetrizer and antisymmetrizer on `ℂ² ⊗ ℂ²`

On the tensor square of `ℂ² = EuclideanSpace ℂ (Fin 2)` the general traces
`TensorProduct.trace_symmetrizer` and `TensorProduct.trace_antisymmetrizer`, `n (n + 1) / 2` and
`n (n - 1) / 2` for `n = 2`, evaluate to `3` and `1`. Over `ℂ` these are the dimensions of the
symmetric and antisymmetric parts of `ℂ² ⊗ ℂ²`; that rank statement is not formalised here. For
two spin-`1/2` systems, whose spin space is `ℂ²`, the two parts are the spin-triplet and the
spin-singlet channels.

For a `2 × 2` matrix `A`, the tensor square `A ⊗ A` acts on the one-dimensional antisymmetric
part of `𝕜² ⊗ 𝕜²` by the determinant of `A`: `(A ⊗ A) (1 - P₁₂) = det A (1 - P₁₂)`, where `P₁₂`
exchanges the two factors. For a spin-`1/2` operator `A = a · σ`, whose determinant is `-(a · a)`,
this says that on the spin singlet the two spin projections along any axis are opposite.

The algebraic file `EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.Symmetrizer.Basic` does
not depend on `EuclideanSpace`; this file adds that dependency for the specialisation alone.

## Main results

* `TensorProduct.trace_antisymmetrizer_euclideanSpace_fin_two`,
  `TensorProduct.trace_symmetrizer_euclideanSpace_fin_two`: the antisymmetrizer and the
  symmetrizer of `ℂ² ⊗ ℂ²` have traces `1` and `3`.
* `TensorProduct.map_toEuclideanLin_mul_one_sub_comm`: `(A ⊗ A) (1 - P₁₂) = det A (1 - P₁₂)` for
  a `2 × 2` matrix `A`.
-/

public section

namespace TensorProduct

/-- The antisymmetrizer of `ℂ² ⊗ ℂ²` has trace `1`, which over `ℂ` is the dimension of the
antisymmetric part, the spin-singlet channel of two spin-`1/2` systems; that rank statement is not
formalised here. -/
@[simp]
theorem trace_antisymmetrizer_euclideanSpace_fin_two :
    LinearMap.trace ℂ _ (antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2))) = 1 := by
  rw [trace_antisymmetrizer, finrank_euclideanSpace_fin, invOf_eq_inv]
  norm_num

/-- The symmetrizer of `ℂ² ⊗ ℂ²` has trace `3`, which over `ℂ` is the dimension of the symmetric
part, the spin-triplet channel of two spin-`1/2` systems; that rank statement is not formalised
here. -/
@[simp]
theorem trace_symmetrizer_euclideanSpace_fin_two :
    LinearMap.trace ℂ _ (symmetrizer ℂ (EuclideanSpace ℂ (Fin 2))) = 3 := by
  rw [trace_symmetrizer, finrank_euclideanSpace_fin, invOf_eq_inv]
  norm_num

open Matrix in
/-- The tensor square of a `2 × 2` matrix `A` acts on the antisymmetric part of `𝕜² ⊗ 𝕜²` by the
determinant of `A`: `(A ⊗ A) (1 - P₁₂) = det A (1 - P₁₂)`, where `P₁₂` exchanges the two tensor
factors. -/
theorem map_toEuclideanLin_mul_one_sub_comm {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin 2) (Fin 2) 𝕜) :
    map (toEuclideanLin A) (toEuclideanLin A) *
        (1 - (TensorProduct.comm 𝕜 (EuclideanSpace 𝕜 (Fin 2))
          (EuclideanSpace 𝕜 (Fin 2))).toLinearMap) =
      A.det • (1 - (TensorProduct.comm 𝕜 (EuclideanSpace 𝕜 (Fin 2))
        (EuclideanSpace 𝕜 (Fin 2))).toLinearMap) := by
  -- Compare the matrices of both sides in the product basis `eₐ ⊗ e_b`: each entry is `0` or
  -- `± det A` written out by `Matrix.det_fin_two`.
  let b := (EuclideanSpace.basisFun (Fin 2) 𝕜).toBasis
  apply (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)).injective
  simp only [LinearMap.toMatrix_mul, map_smul, map_sub, LinearMap.toMatrix_one, toMatrix_comm,
    toMatrix_map, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, b]
  ext ⟨α, α'⟩ ⟨β, β'⟩
  fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, det_fin_two] <;> ring

end TensorProduct
