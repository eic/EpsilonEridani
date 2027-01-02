/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.Algebra.BigOperators.Fin

/-!
# Column sums and the matrix action on module-valued families

Mathlib's scoped `Matrix.Module` action combines the entries of a family using the rows of a
matrix. Summing the resulting family weights the inputs by the column sums.

The column sums of a matrix `A` are the entries of `1 ᵥ* A`, so they all vanish exactly when the
constant vector one is a left null vector of `A` (`Matrix.one_vecMul_eq_zero_iff`).
-/

public section

namespace Matrix

/-- The constant vector one is a left null vector of a matrix exactly when every column of the
matrix sums to zero. -/
theorem one_vecMul_eq_zero_iff {m n R : Type*} [Fintype m] [NonAssocSemiring R]
    {A : Matrix m n R} : 1 ᵥ* A = 0 ↔ ∀ j, ∑ i, A i j = 0 := by
  -- `one_vecMul` gives a sum of rows typed as `Matrix`, which `Finset.sum_apply` does not rewrite.
  simp only [funext_iff, vecMul_apply_eq_sum, Pi.one_apply, one_mul, Pi.zero_apply]

namespace Module

variable {n R V : Type*} [Fintype n] [DecidableEq n] [Ring R]
  [AddCommGroup V] [Module R V]

/-- Summing the entries of a matrix action weights the inputs by the column sums. -/
theorem sum_smul_apply (Z : Matrix n n R) (v : n → V) :
    ∑ i, (Z • v) i = ∑ j, ((1 : n → R) ᵥ* Z) j • v j := by
  simp only [Matrix.Module.smul_apply, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

/-- Summing the two entries of a matrix action gives the two column-sum terms. -/
theorem sum_smul_apply_fin_two (Z : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → V) :
    ∑ i, (Z • v) i = (Z 0 0 + Z 1 0) • v 0 + (Z 0 1 + Z 1 1) • v 1 := by
  simp only [sum_smul_apply, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul, Fin.sum_univ_two]

/-- A matrix whose columns sum to one preserves the sum of the family. -/
theorem sum_smul_apply_of_one_vecMul_eq_one (Z : Matrix n n R) (v : n → V)
    (hZ : (1 : n → R) ᵥ* Z = 1) : ∑ i, (Z • v) i = ∑ j, v j := by
  simp only [sum_smul_apply, hZ, Pi.one_apply, one_smul]

end Module

end Matrix
