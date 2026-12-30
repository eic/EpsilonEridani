/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Sigmoid.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Basic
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

private lemma measurable_abs_sigmoid_sub_indicator (R a : ℝ) :
    Measurable fun r : ℝ => |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| := by
  have hsigmoid : Measurable fun r : ℝ => sigmoid ((R - r) / a) := by fun_prop
  have hindicator : Measurable ((Iic R).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hsigmoid.sub hindicator).norm

private lemma integrable_radial_majorant {R a : ℝ} (ha : 0 < a) :
    Integrable fun r : ℝ => (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
  ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < (2 * a)⁻¹)).comp_sub_right R)
    |>.const_mul _

private lemma sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (r : ℝ) :
    r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
  (mul_le_mul_of_nonneg_left (abs_sigmoid_sub_indicator_le R a r) (sq_nonneg r)).trans
    (sq_mul_exp_neg_abs_sub_div_le hR ha)

/-- The quadratic-weighted sigmoid approximation error is integrable on the positive half-line. -/
lemma integrableOn_sq_mul_abs_sigmoid_sub_indicator {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    IntegrableOn
      (fun r : ℝ => r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r|)
      (Ioi 0) := by
  refine (integrable_radial_majorant (R := R) ha).integrableOn.mono' ?_ (.of_forall fun r => ?_)
  · exact Measurable.aestronglyMeasurable
      ((measurable_id.pow_const 2).mul (measurable_abs_sigmoid_sub_indicator R a))
  · rw [Real.norm_of_nonneg (by positivity)]
    exact sq_mul_abs_sigmoid_sub_indicator_le hR ha r

/-- The quadratic-weighted integral of the sigmoid approximation error on the positive
half-line is at most `4 * a * (R + 4 * a) ^ 2`. -/
lemma integral_sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      4 * a * (R + 4 * a) ^ 2 := by
  have hdom := integrable_radial_majorant (R := R) ha
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
      integral_mono (integrableOn_sq_mul_abs_sigmoid_sub_indicator hR ha) hdom.integrableOn
        (sq_mul_abs_sigmoid_sub_indicator_le hR ha)
    _ ≤ ∫ r : ℝ, (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
      setIntegral_le_integral hdom (ae_of_all _ fun _ => by positivity)
    _ = _ := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun r : ℝ => exp (-((2 * a)⁻¹ * |r|))) R,
        TauCeti.integral_exp_neg_mul_abs (by positivity), div_inv_eq_mul]
      ring

private lemma abs_sigmoid_sub_indicator_sqrt_sq_add_sq_le {R a b z : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hz : 0 ≤ z) :
    |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)| ≤
      exp (-(4 * R * a)⁻¹ * (z - √(R ^ 2 - b ^ 2)) ^ 2) +
      exp (-((2 * a)⁻¹ * |z - √(R ^ 2 - b ^ 2)|)) :=
  (abs_sigmoid_sub_indicator_le _ _ _).trans
    (exp_neg_abs_sqrt_add_sq_sub_le_exp_neg_sq_add_exp_neg_abs hR ha hz)

private lemma integrable_line_majorant {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (c : ℝ) :
    Integrable fun z : ℝ =>
      exp (-(4 * R * a)⁻¹ * (z - c) ^ 2) + exp (-((2 * a)⁻¹ * |z - c|)) :=
  ((integrable_exp_neg_mul_sq (by positivity : 0 < (4 * R * a)⁻¹)).add
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < (2 * a)⁻¹))).comp_sub_right c

/-- Along a line at offset `b`, the absolute sigmoid approximation error is integrable. -/
lemma integrable_abs_sigmoid_sub_indicator_sqrt_sq_add_sq {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) :
    Integrable fun z : ℝ => |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)| := by
  let f : ℝ → ℝ := fun z => |sigmoid ((R - √(z ^ 2 + b ^ 2)) / a) -
        (Iic R).indicator (fun _ => (1 : ℝ)) √(z ^ 2 + b ^ 2)|
  have hmeas : Measurable f :=
    (measurable_abs_sigmoid_sub_indicator R a).comp (by fun_prop)
  have hIoi : IntegrableOn f (Ioi 0) := by
    refine (integrable_line_majorant hR ha √(R ^ 2 - b ^ 2)).integrableOn.mono'
      hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_sigmoid_sub_indicator_sqrt_sq_add_sq_le hR ha hz.le
  simpa only [f, sq_abs] using TauCeti.MeasureTheory.integrable_comp_abs hIoi

/-- Along a line at offset `b`, the integrated sigmoid approximation error is bounded
uniformly in `b`, including for lines that are tangent to or miss the circle of radius `R`. -/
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
        (integrable_abs_sigmoid_sub_indicator_sqrt_sq_add_sq hR ha).integrableOn hdom.integrableOn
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
