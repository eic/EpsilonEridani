/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Antisymmetric matrices

This file extends `Mathlib.LinearAlgebra.Matrix.Symmetric` with the entrywise form of
antisymmetry, the counterpart of `Matrix.IsSymm.apply`. Field strengths and the generators of
rotations are antisymmetric matrices, `Aᵀ = -A`.

## Main results

- `Matrix.apply_eq_neg_of_transpose_eq_neg`: the entries of an antisymmetric matrix change sign
  when the indices are exchanged.
-/

public section

namespace Matrix

/-- The entries of an antisymmetric matrix, `Aᵀ = -A`, change sign when the indices are exchanged:
`A j i = -A i j`. -/
theorem apply_eq_neg_of_transpose_eq_neg {m α : Type*} [Neg α] {A : Matrix m m α} (h : Aᵀ = -A)
    (i j : m) : A j i = -A i j := by
  simpa using Matrix.ext_iff.2 h i j

end Matrix
