/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Angular frequency for Schwartz Fourier transforms

Mathlib's Fourier transform uses frequency in cycles per unit. These formulas express the
transform and the inverse-transform pairing with the phase in radians.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform SchwartzMap

/-- Composing a Schwartz function with multiplication by `2π` expresses its inverse
Fourier transform with the phase `exp(i x s)` and the Jacobian `1/(2π)`. -/
theorem _root_.SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply
    (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) φ)) s =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [Real.inner_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_mk0, smul_eq_mul]
  let g (x : ℝ) := Complex.exp (↑(x * s) * Complex.I) * φ x
  convert Measure.integral_comp_mul_left g (2 * Real.pi) using 1
  · simp [g, mul_assoc]
  · simp [g]

/-- At the angular frequency `x₀`, the Fourier transform has phase `exp(-i x₀ s)`. -/
theorem _root_.SchwartzMap.fourier_apply_div_two_pi (φ : 𝓢(ℝ, ℂ)) (x₀ : ℝ) :
    (𝓕 φ) (x₀ / (2 * Real.pi)) =
      ∫ s : ℝ, φ s * Complex.exp (↑(-(x₀ * s)) * Complex.I) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.inner_apply, smul_eq_mul]
  have hfreq : -2 * Real.pi * (s * (x₀ / (2 * Real.pi))) = -(x₀ * s) := by
    field_simp [Real.pi_ne_zero]
  rw [hfreq, mul_comm]

end EpsilonEridani
