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

Two elementary facts about the real exponential, in the form in which exponentially decaying
estimates such as those for the modified Bessel function `K₁`
(`EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic`) are squared and made uniform:

* `exp_neg_sq`: `exp (-y)² = exp (-2 y)`;
* `add_inv_mul_exp_neg_le_inv`: `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`, a rescaling of
  `(1 + y) exp (-y) ≤ 1`, and its square `add_inv_sq_mul_exp_neg_le_one_div_sq`
  (for `a ≥ 0`): `(a + 1/b)² exp (-2 a b) ≤ 1 / b²`.
-/

public section

open Real

namespace EpsilonEridani

/-- The square of a decaying exponential: `exp (-y)² = exp (-2 y)`. -/
theorem exp_neg_sq (y : ℝ) : exp (-y) ^ 2 = exp (-(2 * y)) := by
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_neg]

/-- `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`: the bound `(1 + y) exp (-y) ≤ 1` at `y = a b`,
divided by `b`. The right-hand side does not depend on `a`. -/
theorem add_inv_mul_exp_neg_le_inv {a b : ℝ} (hb : 0 < b) :
    (a + b⁻¹) * exp (-(a * b)) ≤ b⁻¹ := by
  -- `(1 + y) exp (-y) ≤ exp y exp (-y) = 1` at `y = a b`.
  have hy : (1 + a * b) * exp (-(a * b)) ≤ 1 := by
    calc (1 + a * b) * exp (-(a * b)) ≤ exp (a * b) * exp (-(a * b)) := by
          gcongr
          linarith [add_one_le_exp (a * b)]
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc (a + b⁻¹) * exp (-(a * b)) = b⁻¹ * ((1 + a * b) * exp (-(a * b))) := by
        field_simp
        ring
    _ ≤ b⁻¹ := mul_le_of_le_one_right (inv_pos.2 hb).le hy

/-- The square of `add_inv_mul_exp_neg_le_inv`: `(a + 1/b)² exp (-2 a b) ≤ 1 / b²` for `a ≥ 0` and
`b > 0`, uniformly in `a`. -/
theorem add_inv_sq_mul_exp_neg_le_one_div_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a + b⁻¹) ^ 2 * exp (-(2 * (a * b))) ≤ 1 / b ^ 2 := by
  calc (a + b⁻¹) ^ 2 * exp (-(2 * (a * b))) = ((a + b⁻¹) * exp (-(a * b))) ^ 2 := by
        rw [mul_pow, exp_neg_sq]
    _ ≤ b⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (add_inv_mul_exp_neg_le_inv hb) 2
    _ = 1 / b ^ 2 := by rw [inv_pow, one_div]

end EpsilonEridani
