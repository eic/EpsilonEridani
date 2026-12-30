/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SigmoidExtensions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integral bounds for sigmoid approximation of a step

On the positive radial half-line the approximation has a quadratic-weighted error bound
from TauCeti's two-sided exponential integral. On an offset line, comparison with a
translated Gaussian and two-sided exponential gives a bound independent of the offset.
-/

public section

namespace EpsilonEridani

open MeasureTheory Real Set

/-- The quadratic-weighted integral of the sigmoid approximation error on the positive
half-line is bounded by the integral of a translated two-sided exponential. -/
lemma integral_sq_mul_abs_sigmoid_sub_indicator_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * |sigmoid ((R - r) / a) - (Iic R).indicator (fun _ => 1) r| ≤
      4 * a * (R + 4 * a) ^ 2 := by
  have hdom : Integrable (fun r : ℝ => exp (-((2 * a)⁻¹ * |r - R|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < (2 * a)⁻¹)).comp_sub_right R
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
        (hdom.const_mul _).integrableOn ((ae_restrict_mem measurableSet_Ioi).mono ?_)
      intro r hr
      exact (mul_le_mul_of_nonneg_left (abs_sigmoid_sub_indicator_le R a r) (sq_nonneg r)).trans
        (radial_shell_weight_le hR ha hr.le)
    _ ≤ ∫ r : ℝ, (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) :=
      setIntegral_le_integral (hdom.const_mul _) (ae_of_all _ fun _ => by positivity)
    _ = _ := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun r : ℝ => exp (-((2 * a)⁻¹ * |r|))) R,
        TauCeti.integral_exp_neg_mul_abs (by positivity), div_inv_eq_mul]
      ring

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
  have hdom : Integrable fun z => G (z - c) + E (z - c) := by
    simpa only [Pi.add_apply] using (hG.add hE).comp_sub_right c
  have hle (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : f z ≤ G (z - c) + E (z - c) :=
    (abs_sigmoid_sub_indicator_le _ _ _).trans (shell_exp_le_chord_exp hR ha hz.le)
  have heven : (fun z : ℝ => f |z|) = f := by
    funext z
    simp [f, sq_abs]
  calc
    _ = 2 * ∫ z in Ioi (0 : ℝ), f z := by rw [← integral_comp_abs, heven]
    _ ≤ 2 * ∫ z : ℝ, (G (z - c) + E (z - c)) := by
      gcongr
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom.integrableOn
        ((ae_restrict_mem measurableSet_Ioi).mono hle)).trans
        (setIntegral_le_integral hdom (ae_of_all _ fun z => by dsimp [G, E]; positivity))
    _ = _ := by
      have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (G + E) c
      rw [Pi.add_def] at hshift
      rw [hshift, integral_add hG hE]
      simp only [G, E, integral_gaussian, TauCeti.integral_exp_neg_mul_abs (by positivity :
        0 < (2 * a)⁻¹), div_inv_eq_mul]
      ring

end EpsilonEridani
