/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Exponential
import EpsilonEridani.Mathematics.Analysis.Real.Sqrt.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Elementary exponential bounds

Elementary bounds on the real exponential give uniform decay estimates for the modified Bessel
function `K₁` (`EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic`). They also control the
radial and offset-line errors when approximating a step by a sigmoid.

* `one_add_mul_exp_neg_le_one`: `(1 + y) exp (-y) ≤ 1` for every real `y`.
* `add_inv_mul_exp_neg_le_inv`: its rescaling `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`, and
  its square `add_inv_sq_mul_exp_neg_le_one_div_sq` (for `a ≥ 0`):
  `(a + 1/b)² exp (-2 a b) ≤ 1 / b²`.
* `sq_mul_exp_neg_abs_sub_div_le` absorbs the quadratic radial weight by halving the exponential
  decay rate away from the step.
* `exp_neg_abs_sqrt_sq_add_sq_sub_le_exp_neg_sq_add_exp_neg_abs` bounds radial exponential
  decay along an offset line by the sum of a Gaussian and a two-sided exponential.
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
        rw [mul_pow, sq (exp _), ← exp_add]
        ring_nf
    _ ≤ b⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (add_inv_mul_exp_neg_le_inv hb) 2
    _ = 1 / b ^ 2 := by rw [inv_pow, one_div]

/-- For a step at any `R : ℝ` and decay scale `a > 0`, a quadratic weight can be absorbed
by halving the exponential decay rate. -/
lemma sq_mul_exp_neg_abs_sub_div_le {R a r : ℝ} (ha : 0 < a) :
    r ^ 2 * exp (-(|r - R| / a)) ≤
      (|R| + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) := by
  let x := |r - R| / (4 * a)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hscale : 4 * a * x = |r - R| := by dsimp [x]; field_simp
  have hr : |r| ≤ (|R| + 4 * a) * (1 + x) := calc
    |r| = |(r - R) + R| := by rw [sub_add_cancel]
    _ ≤ |r - R| + |R| := abs_add_le (r - R) R
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg R) hx]
  have hdecay : (1 + x) ^ 2 * exp (-(2 * x)) ≤ 1 := by
    simpa [add_comm x 1] using add_inv_sq_mul_exp_neg_le_one_div_sq hx (b := 1) zero_lt_one
  have hexp : -(|r - R| / a) = -(2 * x) + -(2 * x) := by
    dsimp [x]
    ring
  have hhalf : -(2 * x) = -((2 * a)⁻¹ * |r - R|) := by
    dsimp [x]
    ring
  calc
    _ ≤ ((|R| + 4 * a) * (1 + x)) ^ 2 * exp (-(|r - R| / a)) := by
      rw [← sq_abs r]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr _) (exp_pos _).le
    _ = ((1 + x) ^ 2 * exp (-(2 * x))) * ((|R| + 4 * a) ^ 2 * exp (-(2 * x))) := by
      rw [hexp, exp_add]
      ring
    _ ≤ _ := by
      rw [← hhalf]
      exact mul_le_of_le_one_left (by positivity) hdecay

/-- For `R > 0`, `a > 0`, and `z ≥ 0`, exponential decay in the radial distance to the circle
is bounded by the sum of a Gaussian and a two-sided exponential, both centered at `√(R² - b²)`.
The center is the nonnegative chord coordinate when `|b| ≤ R` and is zero otherwise. -/
lemma exp_neg_abs_sqrt_sq_add_sq_sub_le_exp_neg_sq_add_exp_neg_abs
    {R b z a : ℝ} (hR : 0 < R) (ha : 0 < a) (hz : 0 ≤ z) :
    exp (-(|√(z ^ 2 + b ^ 2) - R| / a)) ≤
      exp (-(4 * R * a)⁻¹ * (z - √(R ^ 2 - b ^ 2)) ^ 2) +
      exp (-((2 * a)⁻¹ * |z - √(R ^ 2 - b ^ 2)|)) := by
  -- Near the surface the radial distance controls a square of the chord distance.
  -- Farther away it controls the chord distance itself.
  let d := |√(z ^ 2 + b ^ 2) - R|
  let t := z - √(R ^ 2 - b ^ 2)
  have ht := sq_sub_sqrt_sq_sub_sq_le (b := b) hR.le hz
  have hd : 0 ≤ d := abs_nonneg _
  rcases le_or_gt d (2 * R) with h | h
  · have hsq : t ^ 2 ≤ 4 * R * d := ht.trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr h)])
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    have hscale : 0 < 4 * R * a := by positivity
    have hdiv := (div_le_div_iff_of_pos_right hscale).mpr hsq
    calc
      -(d / a) = -(4 * R * d / (4 * R * a)) := by field_simp
      _ ≤ -(t ^ 2 / (4 * R * a)) := neg_le_neg hdiv
      _ = -(4 * R * a)⁻¹ * t ^ 2 := by rw [div_eq_inv_mul, neg_mul]
  · have hsq : t ^ 2 ≤ (2 * d) ^ 2 := ht.trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr h.le)])
    have habs : |t| ≤ 2 * d := (abs_le_of_sq_le_sq hsq (by positivity))
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    have hscale : 0 < 2 * a := by positivity
    have hdiv := (div_le_div_iff_of_pos_right hscale).mpr habs
    calc
      -(d / a) = -(2 * d / (2 * a)) := by field_simp
      _ ≤ -(|t| / (2 * a)) := neg_le_neg hdiv
      _ = _ := by rw [div_eq_inv_mul]

end EpsilonEridani
