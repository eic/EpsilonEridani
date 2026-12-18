/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exponential integral representation of the modified Bessel function

The substitution `u = (x/2) exp t` relates the hyperbolic integral defining `K₁` to
`∫₀^∞ exp (-u - x²/(4u)) du`. This representation arises in Fourier transforms of inverse
powers of quadratic functions by integrating over a Gaussian parameter.

## References

* NIST Digital Library of Mathematical Functions, §10.32 (integral representations).
-/

public section

noncomputable section

open Real Set MeasureTheory Filter

namespace EpsilonEridani

/-- The order-one exponential integral representation of the modified Bessel function,
`∫₀^∞ exp (-u - x²/(4u)) du = x K₁(x)` for `x > 0`. -/
theorem integral_exp_neg_sub_sq_div_eq_mul_besselK_one {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), exp (-u - x ^ 2 / (4 * u)) = x * besselK 1 x := by
  let f : ℝ → ℝ := fun u ↦ exp (-u - x ^ 2 / (4 * u))
  have hf : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' (by dsimp [f]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ f u)]
    exact exp_le_exp.2 (sub_le_self _ (by positivity))
  let g : ℝ → ℝ := fun t ↦ exp t * f (x / 2 * exp t)
  have hg : Integrable g := by
    have hs := (integrableOn_Ioi_comp_mul_left_iff f 0 (half_pos hx)).2
      (by simpa using hf)
    exact (integrable_comp_exp (fun u ↦ f (x / 2 * u))).2 hs
  have hsym (t : ℝ) : g t + g (-t) = 2 * (exp (-(x * cosh t)) * cosh t) := by
    have he (v : ℝ) : f (x / 2 * exp v) = exp (-(x * cosh v)) := by
      dsimp [f]
      apply congrArg Real.exp
      rw [cosh_eq, exp_neg]
      field_simp [hx.ne', exp_ne_zero]
      ring
    simp only [g, he, cosh_neg]
    rw [cosh_eq]
    ring
  have hhalf : (∫ t, g t) = 2 * besselK 1 x := by
    have hneg : Integrable (fun t ↦ g (-t)) := hg.comp_neg
    have hsum : (∫ t, g t + g (-t)) = 2 * ∫ t, g t := by
      rw [integral_add hg hneg, integral_neg_eq_self, two_mul]
    have heven : (∫ t : ℝ, exp (-(x * cosh t)) * cosh t) = 2 * besselK 1 x := by
      simpa only [cosh_abs, besselK_one_eq_integral] using
        (integral_comp_abs (f := fun t ↦ exp (-(x * cosh t)) * cosh t))
    rw [show (∫ t, g t + g (-t)) = ∫ t, 2 * (exp (-(x * cosh t)) * cosh t) from
      integral_congr_ae (Eventually.of_forall hsym), integral_const_mul, heven] at hsum
    linarith
  calc
    ∫ u in Ioi (0 : ℝ), f u = (x / 2) * ∫ u in Ioi (0 : ℝ), f (x / 2 * u) := by
      rw [integral_comp_mul_left_Ioi f 0 (half_pos hx), mul_zero, smul_eq_mul]
      field_simp
    _ = (x / 2) * ∫ t, g t := by
      rw [← integral_comp_exp (fun u ↦ f (x / 2 * u))]
      rfl
    _ = x * besselK 1 x := by rw [hhalf]; ring

end EpsilonEridani
