/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Identities for the nonsingular inverse of a matrix

Two identities for `Matrix.inv` over a commutative ring, stated with `IsUnit` hypotheses on the
determinants rather than `Invertible` instances:

* `Matrix.nonsing_inv_mul_eq_mul_nonsing_inv_iff_mul_eq_mul`: for `A` and `B` invertible and
  `X`, `Y` rectangular between them, `A⁻¹ X = Y B⁻¹` iff the intertwining relation `X B = A Y`
  holds.
* `Matrix.one_add_mul_nonsing_inv_one_sub`: for `1 - M` invertible,
  `1 + M (1 - M)⁻¹ = (1 - M)⁻¹`, the matrix form of `1 + m / (1 - m) = 1 / (1 - m)`.

Over a field, the rows of a square matrix are linearly independent exactly when its determinant
is nonzero (`Matrix.linearIndependent_row_iff_det_ne_zero`).
-/

public section

namespace Matrix

variable {m n α : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing α]

/-- For `A` and `B` invertible, `A⁻¹ X = Y B⁻¹` iff `X B = A Y`. -/
theorem nonsing_inv_mul_eq_mul_nonsing_inv_iff_mul_eq_mul {A : Matrix n n α} {B : Matrix m m α}
    {X Y : Matrix n m α} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ * X = Y * B⁻¹ ↔ X * B = A * Y := by
  constructor
  · intro h
    calc X * B = A * (A⁻¹ * X) * B := by rw [mul_nonsing_inv_cancel_left _ _ hA]
      _ = A * Y := by rw [h, Matrix.mul_assoc A, nonsing_inv_mul_cancel_right _ _ hB]
  · intro h
    calc A⁻¹ * X = A⁻¹ * (X * B) * B⁻¹ := by
          rw [Matrix.mul_assoc A⁻¹, mul_nonsing_inv_cancel_right _ _ hB]
      _ = Y * B⁻¹ := by rw [h, nonsing_inv_mul_cancel_left _ _ hA]

/-- If `1 - M` is invertible, then `1 + M (1 - M)⁻¹ = (1 - M)⁻¹`. -/
theorem one_add_mul_nonsing_inv_one_sub {M : Matrix n n α} (h : IsUnit (1 - M).det) :
    1 + M * (1 - M)⁻¹ = (1 - M)⁻¹ := by
  calc 1 + M * (1 - M)⁻¹ = (1 - M + M) * (1 - M)⁻¹ := by
        rw [Matrix.add_mul, mul_nonsing_inv _ h]
    _ = (1 - M)⁻¹ := by rw [sub_add_cancel, Matrix.one_mul]

/-- Over a field, the rows of a square matrix are linearly independent exactly when its
determinant is nonzero. -/
theorem linearIndependent_row_iff_det_ne_zero {K : Type*} [Field K] {A : Matrix n n K} :
    LinearIndependent K A.row ↔ A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, linearIndependent_row_iff_isUnit]

end Matrix
