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

/-- The absolute error of the scaled sigmoid against a step at `R` is the sigmoid evaluated
at the negative scaled distance to the step. -/
@[simp]
lemma abs_sigmoid_sub_indicator_eq (R a r : ℝ) :
    |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => (1 : ℝ)) r| =
      sigmoid (-(|r - R| / a)) := by
  by_cases hr : r ≤ R
  · have hdist : |r - R| = R - r :=
      (abs_sub_comm r R).trans (abs_of_nonneg (sub_nonneg.mpr hr))
    have hnonneg : 0 ≤ 1 - sigmoid ((R - r) / a) := sub_nonneg.mpr (sigmoid_le_one _)
    simp only [indicator_of_mem (mem_Iic.mpr hr), hdist, sigmoid_neg,
      abs_sub_comm (sigmoid ((R - r) / a)) 1, abs_of_nonneg hnonneg]
  · have hdist : |r - R| = r - R := abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hr))
    simp only [indicator_of_notMem (show r ∉ Iic R from hr), sub_zero,
      abs_of_nonneg (sigmoid_nonneg _), hdist, ← neg_div, neg_sub]

/-- The error between the scaled sigmoid and a step at `R` is bounded by an exponential
in the distance to the step. -/
lemma abs_sigmoid_sub_indicator_le (R a r : ℝ) :
    |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => (1 : ℝ)) r| ≤
      exp (-(|r - R| / a)) := by
  simpa only [abs_sigmoid_sub_indicator_eq] using sigmoid_le_exp (-(|r - R| / a))

/-- For `a > 0`, a lower bound `t - C` on the distance to the step at `R` bounds the
sigmoid error by `exp (C / a) * exp (-(a⁻¹ * t))`. -/
lemma abs_sigmoid_sub_indicator_le_mul_exp {R a r t C : ℝ} (ha : 0 < a)
    (ht : t - C ≤ |r - R|) :
    |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      exp (C / a) * exp (-(a⁻¹ * t)) := by
  refine (abs_sigmoid_sub_indicator_le R a r).trans ?_
  rw [← exp_add, exp_le_exp]
  simp only [div_eq_inv_mul]
  linarith [mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)]

/-- The absolute error of the scaled sigmoid against a step is measurable. -/
lemma measurable_abs_sigmoid_sub_indicator (R a : ℝ) :
    Measurable fun r : ℝ => |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| := by
  simp only [abs_sigmoid_sub_indicator_eq]
  fun_prop

/-- For positive diffuseness and any step location, a quadratic weight in the sigmoid error
is absorbed by halving the exponential decay rate. -/
lemma sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (ha : 0 < a) (r : ℝ) :
    r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      (|R| + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
  (mul_le_mul_of_nonneg_left (abs_sigmoid_sub_indicator_le R a r) (sq_nonneg r)).trans
    (sq_mul_exp_neg_abs_sub_div_le ha)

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
