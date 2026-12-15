/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The eigenvalues of a `2 × 2` matrix from a square root of its discriminant

Over a field `K` of characteristic different from two, a `2 × 2` matrix `m` with a square root `r`
of its discriminant, `r² = disc m = (tr m)² - 4 det m`, has the two eigenvalues
`λ± = (tr m ± r) / 2`. This file records the two forms of that statement:

* the characteristic polynomial splits as `(X - λ₊) (X - λ₋)`
  (`Matrix.charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr`);
* the matrix is annihilated by the corresponding product,
  `(m - λ₊) (m - λ₋) = 0` (`Matrix.sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr`).

The two eigenvalues coincide exactly when the discriminant vanishes, which is the parabolic case
of `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo`; the annihilation statement is a
refinement of `Matrix.sub_scalar_sq_eq_discr` from there. It is the input to the closed form of
the exponential of a `2 × 2` matrix (`Matrix.exp_smul_eq_of_mul_eq_zero`).
-/

public section

namespace Matrix

open Polynomial

variable {K : Type*} [Field K] [NeZero (2 : K)] {m : Matrix (Fin 2) (Fin 2) K} {r : K}

/-- If `r² = disc m`, the characteristic polynomial of the `2 × 2` matrix `m` splits as
`(X - λ₊) (X - λ₋)` with the eigenvalues `λ± = (tr m ± r) / 2`. -/
theorem charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr (hr : r ^ 2 = m.discr) :
    m.charpoly = (X - C ((m.trace + r) / 2)) * (X - C ((m.trace - r) / 2)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hdet : m.det = (m.trace ^ 2 - r ^ 2) / 4 := by
    rw [hr, discr_fin_two]
    field_simp
    ring
  rw [charpoly_fin_two, hdet]
  simp only [sub_mul, mul_sub, ← C_mul, ← sq]
  rw [show C ((m.trace + r) / 2) * X = X * C ((m.trace + r) / 2) from (X_mul_C _).symm]
  have htr : C m.trace = C ((m.trace + r) / 2) + C ((m.trace - r) / 2) := by
    rw [← C_add]
    congr 1
    field_simp
    ring
  rw [htr, show (m.trace ^ 2 - r ^ 2) / 4 = (m.trace + r) / 2 * ((m.trace - r) / 2) by
    field_simp; ring, C_mul]
  ring

/-- If `r² = disc m`, the `2 × 2` matrix `m` is annihilated by `(X - λ₊) (X - λ₋)`, with the
eigenvalues `λ± = (tr m ± r) / 2`. -/
theorem sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr (hr : r ^ 2 = m.discr) :
    (m - scalar (Fin 2) ((m.trace + r) / 2)) * (m - scalar (Fin 2) ((m.trace - r) / 2)) = 0 := by
  have h := aeval_self_charpoly m
  rw [charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr hr] at h
  simpa [Algebra.algebraMap_eq_smul_one, scalar_apply, smul_one_eq_diagonal] using h

end Matrix
