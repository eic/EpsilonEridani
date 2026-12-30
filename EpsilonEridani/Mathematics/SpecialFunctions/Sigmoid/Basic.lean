/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Basic

/-!
# Exponential bounds for the sigmoid

Extensions to `Mathlib.Analysis.SpecialFunctions.Sigmoid`: the bound `Real.sigmoid_le_exp`,
`sigmoid x ≤ exp x`. It dominates the logistic function by its exponential tail, which is what
makes the logistic (Woods–Saxon) nuclear density profile integrable over `ℝ³` for positive
diffuseness.
The bound `EpsilonEridani.abs_sigmoid_sub_indicator_le` measures the error against a step function.
-/

public section

namespace Real

/-- The logistic function is bounded by the exponential: `Real.sigmoid x ≤ Real.exp x`. -/
@[bound]
lemma sigmoid_le_exp (x : ℝ) : sigmoid x ≤ exp x := by
  calc sigmoid x = (1 + exp (-x))⁻¹ := sigmoid_def x
    _ ≤ (exp (-x))⁻¹ := inv_anti₀ (exp_pos _) (le_add_of_nonneg_left zero_le_one)
    _ = exp x := by rw [← exp_neg, neg_neg]

end Real

namespace EpsilonEridani

open Real Set

/-- The error between the scaled sigmoid and a step at `R` is bounded by an exponential
in the distance to the step. -/
lemma abs_sigmoid_sub_indicator_le (R a r : ℝ) :
    |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => (1 : ℝ)) r| ≤
      exp (-(|r - R| / a)) := by
  have herror :
      |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => (1 : ℝ)) r| =
        sigmoid (-(|r - R| / a)) := by
    by_cases hr : r ≤ R
    · rw [indicator_of_mem (mem_Iic.mpr hr), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (sigmoid_le_one _)),
        abs_sub_comm r R, abs_of_nonneg (sub_nonneg.mpr hr)]
      exact (sigmoid_neg _).symm
    · rw [indicator_of_notMem (fun h => hr (mem_Iic.mp h)), sub_zero,
        abs_of_nonneg (sigmoid_nonneg _), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hr)),
        ← neg_div, neg_sub]
  rw [herror]
  exact sigmoid_le_exp _

/-- The absolute error of the scaled sigmoid against a step is measurable. -/
lemma measurable_abs_sigmoid_sub_indicator (R a : ℝ) :
    Measurable fun r : ℝ => |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| := by
  have hsigmoid : Measurable fun r : ℝ => sigmoid ((R - r) / a) := by fun_prop
  have hindicator : Measurable ((Iic R).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hsigmoid.sub hindicator).norm

/-- For nonnegative radius and positive diffuseness, a quadratic weight in the sigmoid error
is absorbed by halving the exponential decay rate. -/
lemma sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (r : ℝ) :
    r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
  (mul_le_mul_of_nonneg_left (abs_sigmoid_sub_indicator_le R a r) (sq_nonneg r)).trans
    (sq_mul_exp_neg_abs_sub_div_le hR ha)

/-- For positive radius and diffuseness, the sigmoid error on the nonnegative half of an
offset line is bounded by the sum of a Gaussian and a two-sided exponential. -/
lemma abs_sigmoid_sub_indicator_sqrt_sq_add_sq_le {R a b z : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hz : 0 ≤ z) :
    |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)| ≤
      exp (-(4 * R * a)⁻¹ * (z - √(R ^ 2 - b ^ 2)) ^ 2) +
      exp (-((2 * a)⁻¹ * |z - √(R ^ 2 - b ^ 2)|)) :=
  (abs_sigmoid_sub_indicator_le _ _ _).trans
    (exp_neg_abs_sqrt_add_sq_sub_le_exp_neg_sq_add_exp_neg_abs hR ha hz)

end EpsilonEridani
