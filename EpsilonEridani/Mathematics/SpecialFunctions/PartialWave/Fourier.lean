/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.PlaneWave
public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Fourier transform of a partial wave

The three-dimensional Fourier transform of an integrable function with a degree-`l` spherical
harmonic as its angular factor preserves that factor. Its radial kernel is `j_l(2πρr)`
against `r² dr`, with prefactor `4π (-i)^l`. This is the radial integral to which Fourier
inversion applies in each angular mode.

The convention for the Fourier phase is Mathlib's `exp(-2πi ⟪x, ξ⟫)`. The angular integral
uses `integral_cexp_inner_mul_sphericalHarmonic_of_mem`. See Stein and Weiss, *Introduction
to Fourier Analysis on Euclidean Spaces*, Chapter IV, §3 (Theorem 3.10).
-/

public section

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace EpsilonEridani

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : V) 1

/-- The Fourier transform of a single integrable partial wave, evaluated at frequency
`ρ • x` in direction `x`. The hypothesis `hmode` specifies the radial profile for almost every
positive radius and almost every direction. The formula also holds at zero frequency. -/
theorem fourier_eq_integral_sphericalBesselJ_of_mem_sphericalHarmonicSubmodule
    (l : ℕ) {Y : C(𝕊, ℝ)}
    (hY : ContinuousMap.toLp 2 (volume : Measure V).toSphere ℝ Y ∈
      sphericalHarmonicSubmodule (Fin 3) volume l)
    {f : V → ℂ} {g : ℝ → ℂ} (hf : Integrable f)
    (hmode : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ y : 𝕊 ∂(volume : Measure V).toSphere,
      f (r • (y : V)) = g r * (Y y : ℂ))
    (x : 𝕊) (ρ : ℝ) :
    𝓕 f (ρ • (x : V)) =
      ((4 * Real.pi : ℝ) : ℂ) * (-Complex.I) ^ l * (Y x : ℂ) *
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * sphericalBesselJ l (2 * Real.pi * ρ * r) * g r := by
  let ξ : V := ρ • (x : V)
  let K (v : V) := Complex.exp ((↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) : ℂ) * Complex.I)
  have hK : Integrable (fun v ↦ K v • f v) := by
    simpa only [K, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using
      (Real.fourierIntegral_convergent_iff ξ).mpr hf
  have hphase (r : ℝ) (y : 𝕊) :
      K (r • (y : V)) =
        Complex.exp (Complex.I * (↑(-(2 * Real.pi * ρ * r)) : ℂ) * ↑⟪(x : V), (y : V)⟫_ℝ) := by
    simp only [K, ξ, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (y : V) (x : V)]
    push_cast
    congr 1
    ring
  rw [Real.fourier_eq', TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hK,
    ← integral_const_mul]
  have hdim : Module.finrank ℝ V - 1 = 2 := by simp
  simp only [hdim]
  apply integral_congr_ae
  filter_upwards [hmode] with r hr
  have hAng :
      ∫ y : 𝕊, K (r • (y : V)) • f (r • (y : V)) ∂volume.toSphere =
        g r * ∫ y : 𝕊, Complex.exp (Complex.I * (↑(-(2 * Real.pi * ρ * r)) : ℂ) *
          ↑⟪(x : V), (y : V)⟫_ℝ) * (Y y : ℂ) ∂volume.toSphere := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    simp only [hphase, hy, smul_eq_mul]
    ring
  rw [hAng, integral_cexp_inner_mul_sphericalHarmonic_of_mem volume l hY,
    EuclideanSpace.volume_toSphere_real_univ_fin_three, sphericalBesselJ_neg, Complex.real_smul]
  push_cast
  rw [neg_pow]
  ring

/-- The Fourier transform of an integrable partial wave with a basis spherical harmonic. -/
theorem fourier_eq_integral_sphericalBesselJ_of_sphericalHarmonic
    (l : ℕ) (m : Fin (2 * l + 1)) {f : V → ℂ} {g : ℝ → ℂ} (hf : Integrable f)
    (hmode : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ y : 𝕊 ∂(volume : Measure V).toSphere,
      f (r • (y : V)) = g r * (sphericalHarmonic volume ⟨l, m⟩ y : ℂ))
    (x : 𝕊) (ρ : ℝ) :
    𝓕 f (ρ • (x : V)) =
      ((4 * Real.pi : ℝ) : ℂ) * (-Complex.I) ^ l * (sphericalHarmonic volume ⟨l, m⟩ x : ℂ) *
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * sphericalBesselJ l (2 * Real.pi * ρ * r) * g r :=
  fourier_eq_integral_sphericalBesselJ_of_mem_sphericalHarmonicSubmodule l
    (toLp_sphericalHarmonic_mem_sphericalHarmonicSubmodule volume l m) hf hmode x ρ

end EpsilonEridani
