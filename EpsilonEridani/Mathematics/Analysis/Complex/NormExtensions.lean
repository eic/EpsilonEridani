/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Norm

/-!
# The squared norm of a complex number from its real and imaginary parts

`Complex.norm_add_mul_I` gives `‖x + y i‖ = √(x² + y²)` for real `x`, `y`. Its square,
`Complex.sq_norm_add_mul_I`, is the form in which the norm of a complex off-diagonal entry enters
an entrywise bound `‖b‖² ≤ a c` for a positive-semidefinite matrix, with no square root.

## Main results

* `Complex.sq_norm_add_mul_I`: `‖x + y i‖ ^ 2 = x ^ 2 + y ^ 2`.
-/

public section

namespace Complex

/-- The squared norm of `x + y i` for real `x`, `y` is `x ^ 2 + y ^ 2`: the square of
`Complex.norm_add_mul_I`. -/
lemma sq_norm_add_mul_I (x y : ℝ) : ‖x + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_mul_I, Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))]

end Complex
