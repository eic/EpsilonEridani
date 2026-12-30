/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Fourier
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.SphericalBessel.Zonal

/-!
# The Fourier transform of a radial function in two and three dimensions

TauCeti expresses the Fourier transform of a radial function on an `n`-dimensional inner product
space through the zonal Bessel function `Ω_n`, the mean of a plane wave over the unit sphere. For
`n = 3` that function is elementary, `Ω₃(λ, r) = sin(λ r) / (λ r)`, the spherical Bessel function
`j_0(λ r)` (`besselZonal_three`), and the transform is the one-dimensional integral
`𝓕 f(ξ) = 4π ∫₀^∞ r² j_0(2π ‖ξ‖ r) φ(r) dr` of the radial profile `φ`. This is the form in which
nuclear and nucleon form factors are computed from a spherically symmetric density.

For `n = 2` the zonal function is the Bessel function `Ω₂(λ, r) = J₀(λ r)`, and the transform is the
Hankel transform `𝓕 f(ξ) = 2π ∫₀^∞ r J₀(2π ‖ξ‖ r) φ(r) dr`.

## Main statements

* `fourier_radial_of_finrank_eq_two`: the Fourier transform of a radial function on a
  two-dimensional real inner product space.
* `fourier_radial_of_finrank_eq_three`: the Fourier transform of a radial function on a
  three-dimensional real inner product space.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped FourierTransform

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Fourier transform of a radial function in two dimensions**: if `r φ(r)` is integrable on
`(0, ∞)`, then `𝓕 (φ ∘ ‖·‖) ξ = 2π ∫₀^∞ J₀(2π ‖ξ‖ r) φ(r) r dr` for every `ξ`. -/
theorem fourier_radial_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun r : ℝ => φ r * r) (Ioi 0)) (ξ : E) :
    𝓕 (fun x : E => φ ‖x‖) ξ =
      2 * π * ∫ r in Ioi (0 : ℝ), Complex.besselJ 0 ((2 * π * ‖ξ‖ * r : ℝ) : ℂ) * (φ r * r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  have hJ (r : ℝ) : besselZonal 2 (2 * π) r = Complex.besselJ 0 (2 * π * r) := by
    simpa using cpow_mul_besselZonal_eq_gamma_mul_besselJ 2 (2 * π) r
  rw [fourier_radial_eq_integral_besselZonal φ (by simpa [hE] using hφ), ← measureReal_def,
    InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_two hE, hE]
  simp [hJ, mul_assoc]

/-- **The Fourier transform of a radial function in three dimensions**: if `r² φ(r)` is integrable
on `(0, ∞)`, then `𝓕 (φ ∘ ‖·‖) ξ = 4π ∫₀^∞ sinc (2π ‖ξ‖ r) φ(r) r² dr` for every `ξ`. -/
theorem fourier_radial_of_finrank_eq_three (hE : Module.finrank ℝ E = 3) {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun r : ℝ => φ r * r ^ 2) (Ioi 0)) (ξ : E) :
    𝓕 (fun x : E => φ ‖x‖) ξ =
      4 * π * ∫ r in Ioi (0 : ℝ), (sinc (2 * π * ‖ξ‖ * r) : ℂ) * (φ r * r ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  rw [fourier_radial_eq_integral_besselZonal φ (by simpa [hE] using hφ), ← measureReal_def,
    InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_three hE, hE]
  simp [mul_assoc]

end EpsilonEridani
