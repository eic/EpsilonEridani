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
-/

public section

namespace Matrix

namespace Module

variable {n R V : Type*} [Fintype n] [DecidableEq n] [Ring R]
  [AddCommGroup V] [Module R V]

/-- Summing a matrix action weights the inputs by the column sums. -/
theorem sum_smul (Z : Matrix n n R) (v : n → V) :
    ∑ i, (Z • v) i = ∑ j, ((1 : n → R) ᵥ* Z) j • v j := by
  simp only [Matrix.Module.smul_apply, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

/-- For a two-component family, summing the matrix action gives the two column-sum terms. -/
theorem sum_smul_fin_two (Z : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → V) :
    ∑ i, (Z • v) i = (Z 0 0 + Z 1 0) • v 0 + (Z 0 1 + Z 1 1) • v 1 := by
  simp only [sum_smul, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul, Fin.sum_univ_two]

/-- A matrix whose columns sum to one preserves the sum of the family. -/
theorem sum_smul_of_one_vecMul_eq_one (Z : Matrix n n R) (v : n → V)
    (hZ : (1 : n → R) ᵥ* Z = 1) : ∑ i, (Z • v) i = ∑ j, v j := by
  simp only [sum_smul, hZ, Pi.one_apply, one_smul]

end Module

/-- The diagonal identity plus a nonzero scalar multiple has unit column sums exactly when
the unscaled matrix has zero column sums. -/
theorem one_vecMul_one_add_smul_eq_one_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [NoZeroDivisors R] (M : Matrix n n R) {c : R} (hc : c ≠ 0) :
    (1 : n → R) ᵥ* (1 + c • M) = 1 ↔ (1 : n → R) ᵥ* M = 0 := by
  simp [vecMul_add, vecMul_smul, hc]

end Matrix
