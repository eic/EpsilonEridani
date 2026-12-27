/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument

/-!
# The Fourier transform of a radial function in three dimensions

TauCeti expresses the Fourier transform of a radial function on an `n`-dimensional inner product
space through the zonal Bessel function `Ω_n`, the mean of a plane wave over the unit sphere. For
`n = 3` that function is elementary, `Ω₃(λ, r) = sin(λ r) / (λ r)`, the spherical Bessel function
`j_0(λ r)`, and the transform is the one-dimensional integral
`𝓕 f(ξ) = 4π ∫₀^∞ r² j_0(2π ‖ξ‖ r) φ(r) dr` of the radial profile `φ`. This is the form in which
nuclear and nucleon form factors are computed from a spherically symmetric density.

## Main statements

* `besselZonal_three`: `Ω₃(λ, r) = sinc (λ r)`.
* `fourier_radial_of_finrank_eq_three`: the Fourier transform of a radial function on a
  three-dimensional real inner product space.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped FourierTransform

namespace EpsilonEridani

/-- The zonal Bessel function of three-dimensional space is the cardinal sine:
`Ω₃(λ, r) = sinc (λ r)`. -/
@[simp]
theorem besselZonal_three (lam r : ℝ) : besselZonal 3 lam r = sinc (lam * r) := by
  rcases eq_or_ne (lam * r) 0 with h | h
  · rcases mul_eq_zero.1 h with rfl | rfl <;> simp
  have hw : (lam * r : ℂ) ≠ 0 := by exact_mod_cast h
  have hΓ : Complex.Gamma (3 / 2) = 1 / 2 * Complex.Gamma (1 / 2) := by
    rw [← Complex.Gamma_add_one _ (by norm_num)]
    norm_num
  have hs := Complex.Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four
    (lam * r * Complex.I)
  rw [Complex.sinh_mul_I] at hs
  rw [besselZonal_eq_gamma_mul_regularizedHGFun_mul_I, sinc_of_ne_zero h, Nat.cast_ofNat, hΓ]
  push_cast
  rw [eq_div_iff hw]
  refine mul_right_cancel₀ Complex.I_ne_zero ?_
  linear_combination hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Fourier transform of a radial function in three dimensions**: if `r² φ(r)` is integrable
on `(0, ∞)`, then `𝓕 (φ ∘ ‖·‖) ξ = 4π ∫₀^∞ sinc (2π ‖ξ‖ r) φ(r) r² dr` for every `ξ`. -/
theorem fourier_radial_of_finrank_eq_three (hE : Module.finrank ℝ E = 3) {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun r : ℝ => φ r * r ^ 2) (Ioi 0)) (ξ : E) :
    𝓕 (fun x : E => φ ‖x‖) ξ =
      4 * π * ∫ r in Ioi (0 : ℝ), (sinc (2 * π * ‖ξ‖ * r) : ℂ) * (φ r * r ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  have harea : ((volume : Measure E).toSphere univ).toReal = 4 * π := by
    have hball : volume (Metric.ball (0 : E) 1) = ENNReal.ofReal (π * 4 / 3) := by
      rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) hE]
      norm_num [hE, Nat.doubleFactorial]
    rw [← measureReal_def, Measure.toSphere_real_apply_univ, hE, measureReal_def, hball,
      ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  rw [fourier_radial_eq_integral_besselZonal φ (by simpa [hE] using hφ), harea, hE]
  have hzonal (r : ℝ) : besselZonal 3 (2 * π) (‖ξ‖ * r) = sinc (2 * π * ‖ξ‖ * r) := by
    simpa [mul_assoc] using besselZonal_three (2 * π) (‖ξ‖ * r)
  simp [hzonal]

end EpsilonEridani
