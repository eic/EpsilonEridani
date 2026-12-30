/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Sigmoid.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integral bounds for sigmoid approximation of a step

The quadratic-weighted error controls the three-dimensional normalization integral.
The offset-line estimate controls the thickness error uniformly in the offset. The radial
bound uses TauCeti's two-sided exponential integral, and the line bound also uses Mathlib's
Gaussian integral.
-/

public section

namespace EpsilonEridani

open MeasureTheory Real Set

private lemma integrable_radial_majorant {R a : ℝ} (ha : 0 < a) :
    Integrable fun r : ℝ => (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
  ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < (2 * a)⁻¹)).comp_sub_right R)
    |>.const_mul _

private lemma abs_sigmoid_sub_indicator_le_mul_exp {R a r t C : ℝ} (ha : 0 < a)
    (ht : t - C ≤ |r - R|) :
    |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      exp (C / a) * exp (-(a⁻¹ * t)) := by
  refine (abs_sigmoid_sub_indicator_le R a r).trans ?_
  rw [← exp_add, exp_le_exp]
  simp only [div_eq_inv_mul]
  linarith [mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)]

/-- For positive diffuseness, the quadratic-weighted sigmoid approximation error is
integrable on the real line. -/
lemma integrable_sq_mul_abs_sigmoid_sub_indicator {R a : ℝ} (ha : 0 < a) :
    Integrable fun r : ℝ =>
      r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| := by
  have htail : Integrable fun r : ℝ => r ^ 2 * exp (-(a⁻¹ * |r|)) := by
    simpa only [sq_abs] using TauCeti.MeasureTheory.integrable_comp_abs
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 (inv_pos.mpr ha))
  refine (htail.const_mul (exp (|R| / a))).mono'
    (Measurable.aestronglyMeasurable
      ((measurable_id.pow_const 2).mul (measurable_abs_sigmoid_sub_indicator R a)))
    (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm]
  have hdist : |r| ≤ |r - R| + |R| := by
    simpa only [sub_add_cancel] using abs_add_le (r - R) R
  exact mul_le_mul_of_nonneg_left
    (abs_sigmoid_sub_indicator_le_mul_exp ha (sub_le_iff_le_add.mpr hdist)) (sq_nonneg r)

/-- For positive diffuseness, the quadratic-weighted sigmoid approximation error is
integrable on the positive half-line. -/
lemma integrableOn_sq_mul_abs_sigmoid_sub_indicator {R a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun r : ℝ => r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r|)
      (Ioi 0) :=
  (integrable_sq_mul_abs_sigmoid_sub_indicator ha).integrableOn

/-- For nonnegative radius and positive diffuseness, the quadratic-weighted integral of the
sigmoid approximation error over the real line is at most `4 * a * (R + 4 * a) ^ 2`. -/
lemma integral_sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    ∫ r : ℝ, r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      4 * a * (R + 4 * a) ^ 2 := by
  calc
    _ ≤ ∫ r : ℝ, (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
      integral_mono (integrable_sq_mul_abs_sigmoid_sub_indicator ha) (integrable_radial_majorant ha)
        (sq_mul_abs_sigmoid_sub_indicator_le hR ha)
    _ = _ := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun r : ℝ => exp (-((2 * a)⁻¹ * |r|))) R,
        TauCeti.integral_exp_neg_mul_abs (by positivity), div_inv_eq_mul]
      ring

/-- For nonnegative radius and positive diffuseness, the quadratic-weighted integral of the
sigmoid approximation error on the positive half-line is at most `4 * a * (R + 4 * a) ^ 2`. -/
lemma setIntegral_sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      4 * a * (R + 4 * a) ^ 2 :=
  (setIntegral_le_integral (integrable_sq_mul_abs_sigmoid_sub_indicator ha)
    (.of_forall fun _ => by positivity)).trans (integral_sq_mul_abs_sigmoid_sub_indicator_le hR ha)

private lemma integrable_line_majorant {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (c : ℝ) :
    Integrable fun z : ℝ =>
      exp (-(4 * R * a)⁻¹ * (z - c) ^ 2) + exp (-((2 * a)⁻¹ * |z - c|)) :=
  ((integrable_exp_neg_mul_sq (by positivity : 0 < (4 * R * a)⁻¹)).add
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < (2 * a)⁻¹))).comp_sub_right c

/-- For positive diffuseness, the absolute sigmoid approximation error is integrable
along a line at any offset `b`. -/
lemma integrable_abs_sigmoid_sub_indicator_sqrt_sq_add_sq {R a b : ℝ} (ha : 0 < a) :
    Integrable fun z : ℝ => |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)| := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (inv_pos.mpr ha)).const_mul (exp (R / a))).mono'
    (((measurable_abs_sigmoid_sub_indicator R a).comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hz : |z| ≤ √(z ^ 2 + b ^ 2) := abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  exact abs_sigmoid_sub_indicator_le_mul_exp ha
    ((sub_le_sub_right hz R).trans (le_abs_self _))

/-- For positive radius and diffuseness, the integrated sigmoid approximation error along
a line at offset `b` is bounded uniformly in `b`, including for lines that are tangent to or
miss the circle of radius `R`. -/
lemma integral_abs_sigmoid_sub_indicator_sqrt_sq_add_sq_le {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∫ z : ℝ, |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)| ≤
      2 * √(π * (4 * R * a)) + 8 * a := by
  let c := √(R ^ 2 - b ^ 2)
  let f : ℝ → ℝ := fun z => |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)|
  let G : ℝ → ℝ := fun z => exp (-(4 * R * a)⁻¹ * z ^ 2)
  let E : ℝ → ℝ := fun z => exp (-((2 * a)⁻¹ * |z|))
  have hG : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  have hE : Integrable E := TauCeti.integrable_exp_neg_mul_abs (by positivity)
  have hdom : Integrable fun z => G (z - c) + E (z - c) := integrable_line_majorant hR ha c
  have heven : (fun z : ℝ => f |z|) = f := by
    funext z
    simp [f, sq_abs]
  calc
    _ = 2 * ∫ z in Ioi (0 : ℝ), f z := by rw [← integral_comp_abs, heven]
    _ ≤ 2 * ∫ z : ℝ, (G (z - c) + E (z - c)) := by
      gcongr
      exact (setIntegral_mono_on
        (integrable_abs_sigmoid_sub_indicator_sqrt_sq_add_sq ha).integrableOn hdom.integrableOn
        measurableSet_Ioi fun _ hz => abs_sigmoid_sub_indicator_sqrt_sq_add_sq_le hR ha hz.le).trans
        (setIntegral_le_integral hdom (ae_of_all _ fun z => by dsimp [G, E]; positivity))
    _ = _ := by
      have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (G + E) c
      rw [Pi.add_def] at hshift
      rw [hshift, integral_add hG hE]
      simp only [G, E, integral_gaussian, TauCeti.integral_exp_neg_mul_abs (by positivity :
        0 < (2 * a)⁻¹), div_inv_eq_mul]
      ring

end EpsilonEridani
