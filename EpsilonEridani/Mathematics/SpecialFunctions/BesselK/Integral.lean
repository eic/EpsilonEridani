/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Exponential integral representation of the modified Bessel function

The substitution `u = (x/2) exp t` relates the hyperbolic integral defining `K_ν` to
`∫₀^∞ u^(ν-1) exp (-u - x²/(4u)) du`. This representation arises in Fourier transforms of inverse
powers of quadratic functions by integrating over a Gaussian parameter.

## References

* NIST Digital Library of Mathematical Functions, §10.32, equation 10.32.10 with order `-ν`.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter

namespace EpsilonEridani

private theorem besselK_integrand_comp_abs (ν x : ℝ) :
    (fun t ↦ exp (-(x * cosh |t|)) * cosh (ν * |t|)) =
      (fun t ↦ exp (-(x * cosh t)) * cosh (ν * t)) := by
  funext t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, cosh_neg, mul_neg, cosh_neg]

/-- The even integrand defining `K_ν(x)` is integrable over the real line for `x > 0`. -/
theorem integrable_besselK_integrand (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t ↦ exp (-(x * cosh t)) * cosh (ν * t)) := by
  rw [← besselK_integrand_comp_abs ν x]
  exact TauCeti.MeasureTheory.integrable_comp_abs (integrableOn_besselK_integrand ν hx)

/-- The full-line hyperbolic integral of `exp (νt - x cosh t)` equals twice `K_ν(x)`
for `x > 0`. -/
theorem integral_exp_mul_exp_neg_mul_cosh_eq_two_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ t, exp (ν * t) * exp (-(x * cosh t))) = 2 * besselK ν x := by
  let g : ℝ → ℝ := fun t ↦ exp (ν * t) * exp (-(x * cosh t))
  let d : ℝ → ℝ := fun t ↦ exp (-(x * cosh t)) * cosh (ν * t)
  have hd : Integrable d := integrable_besselK_integrand ν hx
  -- Adding the reflected integrand recovers twice the even integrand of K_ν.
  have hsym (t : ℝ) : g t + g (-t) = 2 * d t := by
    simp only [g, d, mul_neg, cosh_neg, cosh_eq (ν * t)]
    ring
  have hg : Integrable g := by
    refine (hd.const_mul 2).mono' (by dsimp [g]; fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity), ← hsym]
    exact le_add_of_nonneg_right (by dsimp [g]; positivity)
  have hsum : (∫ t, g t + g (-t)) = 2 * ∫ t, g t := by
    rw [integral_add hg hg.comp_neg, integral_neg_eq_self, two_mul]
  have heven : (∫ t, d t) = 2 * besselK ν x := by
    have habs : (fun t ↦ d |t|) = d := besselK_integrand_comp_abs ν x
    rw [← habs, integral_comp_abs, besselK_def]
  rw [show (∫ t, g t + g (-t)) = ∫ t, 2 * d t from
    integral_congr_ae (Eventually.of_forall hsym), integral_const_mul, heven] at hsum
  simpa [g] using (show (∫ t, g t) = 2 * besselK ν x by linarith)

/-- The exponential integral representation of the modified Bessel function of real order `ν`,
`∫₀^∞ u^(ν-1) exp (-u - x²/(4u)) du = 2 (x/2)^ν K_ν(x)` for `x > 0`. -/
theorem integral_rpow_mul_exp_neg_sub_sq_div_eq_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-u - x ^ 2 / (4 * u)) =
      2 * (x / 2) ^ ν * besselK ν x := by
  let f : ℝ → ℝ := fun u ↦ u ^ (ν - 1) * exp (-u - x ^ 2 / (4 * u))
  let g : ℝ → ℝ := fun t ↦ exp (ν * t) * exp (-(x * cosh t))
  -- Substitute u = (x/2) exp t, including the Jacobian.
  have hchange (t : ℝ) : (x / 2) * (exp t * f (x / 2 * exp t)) =
      (x / 2) ^ ν * g t := by
    have he : exp (-(x / 2 * exp t) - x ^ 2 / (4 * (x / 2 * exp t))) =
        exp (-(x * cosh t)) := by
      apply congrArg Real.exp
      rw [cosh_eq, exp_neg]
      field_simp [hx.ne', exp_ne_zero]
      ring
    have hp : (x / 2) * (x / 2) ^ (ν - 1) = (x / 2) ^ ν := by
      rw [Real.rpow_sub_one (half_pos hx).ne']
      field_simp
    have ht : exp t * exp t ^ (ν - 1) = exp (ν * t) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      ring_nf
    simp only [f, g, Real.mul_rpow (half_pos hx).le (exp_pos t).le, he]
    calc
      _ = ((x / 2) * (x / 2) ^ (ν - 1)) * (exp t * exp t ^ (ν - 1)) *
          exp (-(x * cosh t)) := by ring
      _ = _ := by rw [hp, ht]; ring
  calc
    ∫ u in Ioi (0 : ℝ), f u = (x / 2) * ∫ u in Ioi (0 : ℝ), f (x / 2 * u) := by
      simpa only [mul_zero, smul_eq_mul] using
        (integral_comp_mul_left_Ioi' f 0 (half_pos hx)).symm
    _ = (x / 2) * ∫ t, exp t * f (x / 2 * exp t) := by
      rw [← integral_comp_exp (fun u ↦ f (x / 2 * u))]
      simp only [smul_eq_mul]
    _ = (x / 2) ^ ν * ∫ t, g t := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hchange)
    _ = 2 * (x / 2) ^ ν * besselK ν x := by
      rw [show (∫ t, g t) = 2 * besselK ν x from
        integral_exp_mul_exp_neg_mul_cosh_eq_two_mul_besselK ν hx]
      ring

end EpsilonEridani
