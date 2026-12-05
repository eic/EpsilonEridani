/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.Symmetrizer.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The symmetrizer and antisymmetrizer on `ℂ² ⊗ ℂ²`

On the tensor square of `ℂ² = EuclideanSpace ℂ (Fin 2)` the general traces
`TensorProduct.trace_symmetrizer` and `TensorProduct.trace_antisymmetrizer`, `n (n + 1) / 2` and
`n (n - 1) / 2` for `n = 2`, evaluate to `3` and `1`. Over `ℂ` these are the dimensions of the
symmetric and antisymmetric parts of `ℂ² ⊗ ℂ²`; that rank statement is not formalised here. For
two spin-`1/2` systems, whose spin space is `ℂ²`, the two parts are the spin-triplet and the
spin-singlet channels.

The algebraic file `EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.Symmetrizer.Basic` does
not depend on `EuclideanSpace`; this file adds that dependency for the specialisation alone.

## Main results

* `TensorProduct.trace_antisymmetrizer_euclideanSpace_fin_two`,
  `TensorProduct.trace_symmetrizer_euclideanSpace_fin_two`: the antisymmetrizer and the
  symmetrizer of `ℂ² ⊗ ℂ²` have traces `1` and `3`.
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

end TensorProduct
