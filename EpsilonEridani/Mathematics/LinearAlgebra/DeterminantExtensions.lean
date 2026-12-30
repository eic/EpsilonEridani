/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.Determinant.TensorProduct

/-!
# The determinant of a matrix acting on vectors with entries in a module

This file extends `Mathlib.LinearAlgebra.Determinant`. A square matrix `A` over a commutative ring
`R` acts on `ι → M` for every `R`-module `M`, by `(A x) i = ∑ j, A i j • x j`. When `M` is finite
free, the determinant of this action is `A.det ^ finrank R M`, since the action is `A ⊗ id` on
`(ι → R) ⊗ M`. This complements `LinearMap.det_pi`, the case of an operator acting separately on
each entry.

## Main results

* `LinearMap.det_pi_sum_smul_proj`: the determinant of the action is `A.det ^ finrank R M`.
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [Fintype ι] [DecidableEq ι]

/-- A square matrix `A` acting on vectors with entries in a finite free module `M` has determinant
`A.det ^ finrank R M`. -/
theorem det_pi_sum_smul_proj (A : Matrix ι ι R) :
    LinearMap.det (LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j :
      (ι → M) →ₗ[R] (ι → M)) = A.det ^ Module.finrank R M := by
  let φ := TensorProduct.piScalarRight R R M ι
  have hconj : (LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j : (ι → M) →ₗ[R] (ι → M)) =
      φ.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (A.mulVecLin) ∘ₗ φ.symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
    ext m j i
    simp [φ, Pi.single_apply, ite_smul]
  rw [hconj, LinearMap.det_conj, LinearMap.det_tensorProductMap, LinearMap.det_id, one_pow, one_mul,
    Matrix.det_mulVecLin]

end LinearMap
