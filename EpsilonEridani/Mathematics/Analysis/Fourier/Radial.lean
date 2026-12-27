/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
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

* `besselZonal_three_of_ne_zero`: `Ω₃(λ, r) = sin (λ r) / (λ r)` for a complex frequency `λ`, and
  `besselZonal_three`: `Ω₃(λ, r) = sinc (λ r)` for a real one.
* `fourier_radial_of_finrank_eq_three`: the Fourier transform of a radial function on a
  three-dimensional real inner product space.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped FourierTransform

namespace EpsilonEridani

/-- The zonal Bessel function of three-dimensional space at a complex frequency:
`Ω₃(λ, r) = sin (λ r) / (λ r)`, where `λ r ≠ 0`. At `λ r = 0` its value is `1`. -/
theorem besselZonal_three_of_ne_zero {lam : ℂ} {r : ℝ} (h : lam * r ≠ 0) :
    besselZonal 3 lam r = Complex.sin (lam * r) / (lam * r) := by
  have hΓ : Complex.Gamma (3 / 2) = 1 / 2 * Complex.Gamma (1 / 2) := by
    rw [← Complex.Gamma_add_one _ (by norm_num)]
    norm_num
  have hs := Complex.Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four
    (lam * r * Complex.I)
  rw [Complex.sinh_mul_I] at hs
  rw [besselZonal_eq_gamma_mul_regularizedHGFun_mul_I, Nat.cast_ofNat, hΓ, eq_div_iff h]
  refine mul_right_cancel₀ Complex.I_ne_zero ?_
  linear_combination hs

/-- The zonal Bessel function of three-dimensional space at a real frequency is the cardinal sine:
`Ω₃(λ, r) = sinc (λ r)`, with the value `1` at `λ r = 0` included. -/
theorem besselZonal_three (lam r : ℝ) : besselZonal 3 lam r = sinc (lam * r) := by
  rcases eq_or_ne (lam * r) 0 with h | h
  · rcases mul_eq_zero.1 h with rfl | rfl <;> simp
  · rw [besselZonal_three_of_ne_zero (by exact_mod_cast h), sinc_of_ne_zero h]
    simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Fourier transform of a radial function in three dimensions**: if `r² φ(r)` is integrable
on `(0, ∞)`, then `𝓕 (φ ∘ ‖·‖) ξ = 4π ∫₀^∞ sinc (2π ‖ξ‖ r) φ(r) r² dr` for every `ξ`. -/
theorem fourier_radial_of_finrank_eq_three (hE : Module.finrank ℝ E = 3) {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun r : ℝ => φ r * r ^ 2) (Ioi 0)) (ξ : E) :
    𝓕 (fun x : E => φ ‖x‖) ξ =
      4 * π * ∫ r in Ioi (0 : ℝ), (sinc (2 * π * ‖ξ‖ * r) : ℂ) * (φ r * r ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  rw [fourier_radial_eq_integral_besselZonal φ (by simpa [hE] using hφ), ← measureReal_def,
    InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_three hE, hE]
  have hzonal (r : ℝ) : besselZonal 3 (2 * π) (‖ξ‖ * r) = sinc (2 * π * ‖ξ‖ * r) := by
    simpa [mul_assoc] using besselZonal_three (2 * π) (‖ξ‖ * r)
  simp [hzonal]

end EpsilonEridani
