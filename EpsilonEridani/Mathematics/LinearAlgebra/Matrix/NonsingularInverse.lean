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

* `Matrix.nonsing_inv_mul_eq_mul_nonsing_inv_of_mul_eq_mul`: an intertwining relation `X B = A Y`
  with `A` and `B` invertible gives `A⁻¹ X = Y B⁻¹`.
* `Matrix.one_sub_mul_nonsing_inv_one_add`: for `1 + M` invertible,
  `1 - M (1 + M)⁻¹ = (1 + M)⁻¹`, the matrix form of `1 - m / (1 + m) = 1 / (1 + m)`.
-/

public section

namespace Matrix

variable {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]

/-- If `X B = A Y` with `A` and `B` invertible, then `A⁻¹ X = Y B⁻¹`. -/
theorem nonsing_inv_mul_eq_mul_nonsing_inv_of_mul_eq_mul {A B X Y : Matrix n n α}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (h : X * B = A * Y) : A⁻¹ * X = Y * B⁻¹ :=
  calc A⁻¹ * X = A⁻¹ * (X * B) * B⁻¹ := by
        rw [Matrix.mul_assoc A⁻¹, mul_nonsing_inv_cancel_right _ _ hB]
    _ = Y * B⁻¹ := by rw [h, nonsing_inv_mul_cancel_left _ _ hA]

/-- If `1 + M` is invertible, then `1 - M (1 + M)⁻¹ = (1 + M)⁻¹`. -/
theorem one_sub_mul_nonsing_inv_one_add {M : Matrix n n α} (h : IsUnit (1 + M).det) :
    1 - M * (1 + M)⁻¹ = (1 + M)⁻¹ := by
  calc 1 - M * (1 + M)⁻¹ = (1 + M - M) * (1 + M)⁻¹ := by
        rw [Matrix.sub_mul, mul_nonsing_inv _ h]
    _ = (1 + M)⁻¹ := by rw [add_sub_cancel_right, Matrix.one_mul]

end Matrix
