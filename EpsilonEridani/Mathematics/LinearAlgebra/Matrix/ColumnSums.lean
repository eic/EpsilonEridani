/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Column sums and the matrix action on module-valued families

Mathlib's scoped `Matrix.Module` action combines the entries of a family using the rows of a
matrix. Summing the resulting family weights the inputs by the column sums. The action also
commutes with Bochner integration of integrable components.
-/

public section

namespace EpsilonEridani

open Matrix MeasureTheory
open scoped Matrix.Module

section MatrixSMul

variable {n R V : Type*} [Fintype n] [DecidableEq n] [Ring R]
  [AddCommGroup V] [Module R V]

/-- Summing a matrix action weights the inputs by the column sums. -/
theorem sum_matrix_smul (Z : Matrix n n R) (v : n → V) :
    ∑ i, (Z • v) i = ∑ j, ((1 : n → R) ᵥ* Z) j • v j := by
  simp only [Matrix.Module.smul_apply, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

/-- For a two-component family, summing the matrix action gives the two column-sum terms. -/
theorem sum_matrix_smul_fin_two (Z : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → V) :
    ∑ i, (Z • v) i = (Z 0 0 + Z 1 0) • v 0 + (Z 0 1 + Z 1 1) • v 1 := by
  simp only [sum_matrix_smul, Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul, Fin.sum_univ_two]

/-- A matrix whose columns sum to one preserves the sum of the family. -/
theorem sum_matrix_smul_of_one_vecMul_eq_one (Z : Matrix n n R) (v : n → V)
    (hZ : (1 : n → R) ᵥ* Z = 1) : ∑ i, (Z • v) i = ∑ j, v j := by
  simp only [sum_matrix_smul, hZ, Pi.one_apply, one_smul]

end MatrixSMul

/-- The diagonal identity plus a nonzero scalar multiple has unit column sums exactly when
the unscaled matrix has zero column sums. -/
theorem one_vecMul_one_add_smul_eq_one_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (M : Matrix n n R) {c : R} (hc : c ≠ 0) :
    (1 : n → R) ᵥ* (1 + c • M) = 1 ↔ (1 : n → R) ᵥ* M = 0 := by
  simp [vecMul_add, vecMul_smul, hc]

/-- The matrix action commutes with Bochner integration of integrable components. -/
theorem integral_matrix_smul {n X 𝕜 E : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace X] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {ν : Measure X}
    (Z : Matrix n n 𝕜) (v : X → n → E) (hv : ∀ j, Integrable (fun x => v x j) ν) (i : n) :
    ∫ x, (Z • v x) i ∂ν = (Z • fun j => ∫ x, v x j ∂ν) i := by
  simp only [Matrix.Module.smul_apply]
  rw [integral_finsetSum _ (fun j _ => (hv j).fun_smul (Z i j))]
  simp only [integral_smul]

end EpsilonEridani
