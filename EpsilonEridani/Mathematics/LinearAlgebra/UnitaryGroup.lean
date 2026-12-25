/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# One-by-one unitary matrices and orthogonal matrices

A matrix indexed by a type with exactly one element is unitary iff its only entry is unitary.
An element of the orthogonal group is inverted by its transpose on either side.

## Main results

* `Matrix.mem_unitary_iff_of_unique`: a one-by-one matrix over a star semiring is unitary iff its
  entry is unitary.
* `Matrix.orthogonalGroup.coe_mul_transpose`, `Matrix.orthogonalGroup.coe_transpose_mul`:
  `A Aᵀ = 1` and `Aᵀ A = 1` for `A` in the orthogonal group.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- A matrix with a single row and column is unitary iff its entry is unitary. -/
@[simp]
theorem mem_unitary_iff_of_unique [Semiring R] [StarRing R] [Unique n] (S : Matrix n n R) :
    S ∈ unitary (Matrix n n R) ↔ S default default ∈ unitary R := by
  -- With one row and column, `S` is the diagonal matrix of its constant entry.
  have hS : S = diagonal (Function.const n (S default default)) := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default, diagonal_apply_eq,
      Function.const_apply]
  rw [hS, diagonal_mem_unitary, Pi.const_mem_unitary_iff, diagonal_apply_eq, Function.const_apply]

/-- An element of the orthogonal group is right-inverted by its transpose: `A Aᵀ = 1`. -/
theorem orthogonalGroup.coe_mul_transpose [CommRing R] (A : orthogonalGroup n R) :
    (A : Matrix n n R) * (A : Matrix n n R)ᵀ = 1 :=
  (mem_orthogonalGroup_iff n R).mp A.property

/-- An element of the orthogonal group is left-inverted by its transpose: `Aᵀ A = 1`. -/
theorem orthogonalGroup.coe_transpose_mul [CommRing R] (A : orthogonalGroup n R) :
    (A : Matrix n n R)ᵀ * (A : Matrix n n R) = 1 :=
  (mem_orthogonalGroup_iff' n R).mp A.property

end Matrix
