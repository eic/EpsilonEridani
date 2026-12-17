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
`λ± = (tr m ± r) / 2`. This file records the basic facts about them:

* they multiply to the determinant (`Matrix.trace_add_div_two_mul_trace_sub_div_two`), and
  coincide exactly when the discriminant vanishes
  (`Matrix.trace_add_div_two_eq_trace_sub_div_two_iff`);
* the characteristic polynomial splits as `(X - λ₊) (X - λ₋)`
  (`Matrix.charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr`);
* the matrix is annihilated by the corresponding product,
  `(m - λ₊) (m - λ₋) = 0` (`Matrix.sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr`), and when
  the discriminant vanishes `m - λ₊` squares to zero
  (`Matrix.sub_scalar_sq_eq_zero_of_sq_eq_discr_of_discr_eq_zero`).

A vanishing discriminant covers both the scalar matrices and the parabolic ones
(`Matrix.IsParabolic` in `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo`); the
annihilation statement is a refinement of `Matrix.sub_scalar_sq_eq_discr` from there. It is the
input to the closed form of the exponential of a `2 × 2` matrix
(`Matrix.exp_smul_eq_of_sub_mul_sub_eq_zero`).
-/

public section

namespace Matrix

open Polynomial

variable {K : Type*} [Field K] [NeZero (2 : K)] {m : Matrix (Fin 2) (Fin 2) K} {r : K}

/-- If `r² = disc m`, the eigenvalues `λ± = (tr m ± r) / 2` of the `2 × 2` matrix `m` multiply to
its determinant. -/
theorem trace_add_div_two_mul_trace_sub_div_two (hr : r ^ 2 = m.discr) :
    (m.trace + r) / 2 * ((m.trace - r) / 2) = m.det := by
  rw [discr_fin_two] at hr
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  field_simp
  linear_combination -hr

/-- If `r² = disc m`, the eigenvalues `λ± = (tr m ± r) / 2` of the `2 × 2` matrix `m` coincide
exactly when its discriminant vanishes. -/
theorem trace_add_div_two_eq_trace_sub_div_two_iff (hr : r ^ 2 = m.discr) :
    (m.trace + r) / 2 = (m.trace - r) / 2 ↔ m.discr = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [← hr, pow_eq_zero_iff two_ne_zero, div_left_inj₀ h2, ← sub_eq_zero,
    show m.trace + r - (m.trace - r) = 2 * r by ring, mul_eq_zero, or_iff_right h2]

/-- If `r² = disc m`, the characteristic polynomial of the `2 × 2` matrix `m` splits as
`(X - λ₊) (X - λ₋)` with the eigenvalues `λ± = (tr m ± r) / 2`. -/
theorem charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr (hr : r ^ 2 = m.discr) :
    m.charpoly = (X - C ((m.trace + r) / 2)) * (X - C ((m.trace - r) / 2)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hs : C ((m.trace + r) / 2) + C ((m.trace - r) / 2) = C m.trace := by
    rw [← C_add]
    congr 1
    field_simp
    ring
  have hp : C ((m.trace + r) / 2) * C ((m.trace - r) / 2) = C m.det := by
    rw [← C_mul, trace_add_div_two_mul_trace_sub_div_two hr]
  rw [charpoly_fin_two]
  linear_combination X * hs - hp

/-- If `r² = disc m`, the `2 × 2` matrix `m` is annihilated by `(X - λ₊) (X - λ₋)`, with the
eigenvalues `λ± = (tr m ± r) / 2`. -/
theorem sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr (hr : r ^ 2 = m.discr) :
    (m - scalar (Fin 2) ((m.trace + r) / 2)) * (m - scalar (Fin 2) ((m.trace - r) / 2)) = 0 := by
  -- write `m - λ± = n ∓ s` with `n = m - tr m / 2` and the central `s = r / 2`
  set n := m - scalar (Fin 2) (m.trace / 2)
  have hp : m - scalar (Fin 2) ((m.trace + r) / 2) = n - scalar (Fin 2) (r / 2) := by
    rw [sub_sub, ← map_add, add_div]
  have hm : m - scalar (Fin 2) ((m.trace - r) / 2) = n + scalar (Fin 2) (r / 2) := by
    rw [sub_add, ← map_sub, sub_div]
  have hc : Commute n (scalar (Fin 2) (r / 2)) :=
    (scalar_commute (r / 2) (fun _ => Commute.all _ _) n).symm
  rw [hp, hm, ← hc.mul_self_sub_mul_self_eq', ← sq, ← sq, sub_scalar_sq_eq_discr, ← map_pow, ← hr,
    div_pow]
  norm_num

/-- If `r² = disc m` and the discriminant of the `2 × 2` matrix `m` vanishes, then `m - λ₊`
squares to zero, for the double eigenvalue `λ₊ = λ₋ = (tr m + r) / 2`. -/
theorem sub_scalar_sq_eq_zero_of_sq_eq_discr_of_discr_eq_zero (hr : r ^ 2 = m.discr)
    (h : m.discr = 0) : (m - scalar (Fin 2) ((m.trace + r) / 2)) ^ 2 = 0 := by
  have h' := sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr hr
  rwa [← (trace_add_div_two_eq_trace_sub_div_two_iff hr).2 h, ← sq] at h'

end Matrix
