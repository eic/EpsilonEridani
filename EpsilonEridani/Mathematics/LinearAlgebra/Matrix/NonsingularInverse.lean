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
* `Matrix.one_sub_smul_mul_mul_nonsing_inv`: for `A = 1 + c D K` invertible,
  `1 - c D (K A⁻¹) = A⁻¹`, the matrix form of `1 - c d k / (1 + c d k) = 1 / (1 + c d k)`.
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

/-- If `A = 1 + c D K` is invertible, then `1 - c D (K A⁻¹) = A⁻¹`. -/
theorem one_sub_smul_mul_mul_nonsing_inv {c : α} {D K : Matrix n n α}
    (hA : IsUnit (1 + c • (D * K)).det) :
    1 - c • (D * (K * (1 + c • (D * K))⁻¹)) = (1 + c • (D * K))⁻¹ := by
  set A := 1 + c • (D * K)
  calc 1 - c • (D * (K * A⁻¹))
      = (A - c • (D * K)) * A⁻¹ := by
        rw [Matrix.sub_mul, mul_nonsing_inv _ hA, Matrix.smul_mul, Matrix.mul_assoc]
    _ = A⁻¹ := by rw [add_sub_cancel_right, Matrix.one_mul]

end Matrix
