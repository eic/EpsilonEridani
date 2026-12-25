/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Norm

/-!
# Extensions of the norm on `ℂ`

The squared norm of a complex multiple of a number given by its real and imaginary parts.

## Main results

* `Complex.sq_norm_mul_add_mul_I`: `‖z (x + y i)‖² = ‖z‖² (x² + y²)` for real `x` and `y`, the
  product form of `Complex.normSq_add_mul_I`, and its variant `Complex.sq_norm_mul_sub_mul_I`
  for `x - y i`.
-/

public section

namespace Complex

/-- The squared norm of `z * (x + y * I)` for real `x` and `y` is `‖z‖² (x² + y²)`: the product
form of `Complex.normSq_add_mul_I`. -/
lemma sq_norm_mul_add_mul_I (z : ℂ) (x y : ℝ) :
    ‖z * (x + y * I)‖ ^ 2 = ‖z‖ ^ 2 * (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_mul, mul_pow, Complex.sq_norm (x + y * I), normSq_add_mul_I]

/-- The squared norm of `z * (x - y * I)` for real `x` and `y` is `‖z‖² (x² + y²)`. -/
lemma sq_norm_mul_sub_mul_I (z : ℂ) (x y : ℝ) :
    ‖z * (x - y * I)‖ ^ 2 = ‖z‖ ^ 2 * (x ^ 2 + y ^ 2) := by
  simpa [sub_eq_add_neg] using sq_norm_mul_add_mul_I z x (-y)

end Complex
