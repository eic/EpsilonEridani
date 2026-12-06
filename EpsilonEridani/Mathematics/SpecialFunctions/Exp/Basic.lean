/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Elementary exponential bounds

An elementary bound on the real exponential, in the form in which exponentially decaying
estimates such as those for the modified Bessel function `K₁`
(`EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic`) are made uniform:

* `one_add_mul_exp_neg_le_one`: `(1 + y) exp (-y) ≤ 1` for every real `y`;
* `add_inv_mul_exp_neg_le_inv`: its rescaling `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`, and
  its square `add_inv_sq_mul_exp_neg_le_one_div_sq` (for `a ≥ 0`):
  `(a + 1/b)² exp (-2 a b) ≤ 1 / b²`.
-/

public section

open Real

namespace EpsilonEridani

/-- `(1 + y) exp (-y) ≤ 1` for every real `y`: `1 + y ≤ exp y`. -/
theorem one_add_mul_exp_neg_le_one (y : ℝ) : (1 + y) * exp (-y) ≤ 1 := by
  calc (1 + y) * exp (-y) ≤ exp y * exp (-y) := by
        gcongr
        linarith [add_one_le_exp y]
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`: the bound `one_add_mul_exp_neg_le_one` at
`y = a b`, divided by `b`. The right-hand side does not depend on `a`. -/
theorem add_inv_mul_exp_neg_le_inv {a b : ℝ} (hb : 0 < b) :
    (a + b⁻¹) * exp (-(a * b)) ≤ b⁻¹ := by
  calc (a + b⁻¹) * exp (-(a * b)) = b⁻¹ * ((1 + a * b) * exp (-(a * b))) := by
        field_simp
        ring
    _ ≤ b⁻¹ := mul_le_of_le_one_right (inv_pos.2 hb).le (one_add_mul_exp_neg_le_one _)

/-- The square of `add_inv_mul_exp_neg_le_inv`: `(a + 1/b)² exp (-2 a b) ≤ 1 / b²` for `a ≥ 0` and
`b > 0`, uniformly in `a`. -/
theorem add_inv_sq_mul_exp_neg_le_one_div_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a + b⁻¹) ^ 2 * exp (-(2 * (a * b))) ≤ 1 / b ^ 2 := by
  calc (a + b⁻¹) ^ 2 * exp (-(2 * (a * b))) = ((a + b⁻¹) * exp (-(a * b))) ^ 2 := by
        rw [mul_pow, sq (exp _), ← exp_add, ← neg_add, ← two_mul]
    _ ≤ b⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (add_inv_mul_exp_neg_le_inv hb) 2
    _ = 1 / b ^ 2 := by rw [inv_pow, one_div]

end EpsilonEridani
