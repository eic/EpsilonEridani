/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Basic
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Prod

/-!
# Transverse inversion of the light-front Fourier transform

For an integrable profile, the light-front Fourier transform is the transverse transform of
the longitudinal slice, by Tau Ceti's `Real.fourier_comp_addEquiv_symm_apply`. Fourier inversion
then evaluates the transverse momentum integral at zero transverse separation.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The longitudinal transform of an integrable profile is integrable in the transverse
separation at each longitudinal frequency. -/
theorem integrable_lightFrontLongitudinalFourier (ω : ℝ)
    {φ : ℝ × D → ℂ} (hφ : Integrable φ) :
    Integrable (lightFrontLongitudinalFourier ω φ) := by
  simpa only [← lightFrontLongitudinalFourier_def] using
    Real.integrable_fourier_fst hφ (-(ω / (2 * Real.pi)))

/-- For an integrable profile, the light-front transform is the transverse Fourier transform
of the longitudinal transform, evaluated at transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier (kPlus : ℝ) (kT : D)
    {φ : ℝ × D → ℂ} (hφ : Integrable φ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (lightFrontLongitudinalFourier kPlus φ) ((2 * Real.pi)⁻¹ • kT) := by
  rw [lightFrontFourier_eq_fourier_withLp]
  simpa only [WithLp.addEquiv_symm_apply, ← lightFrontLongitudinalFourier_def] using
    Real.fourier_comp_addEquiv_symm_apply hφ (-(kPlus / (2 * Real.pi))) ((2 * Real.pi)⁻¹ • kT)

/-- Integrating over transverse parton momentum evaluates the longitudinal transform at zero
transverse separation. The profile and transverse Fourier slice must be integrable, and the
longitudinal transform must be continuous at zero. The factor `(2π) ^ finrank ℝ D` converts
transverse Fourier frequency to momentum. -/
theorem integral_lightFrontFourier (kPlus : ℝ) {φ : ℝ × D → ℂ} (hφ : Integrable φ)
    (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (hc : ContinuousAt (lightFrontLongitudinalFourier kPlus φ) (0 : D)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      ((2 * Real.pi : ℝ) ^ Module.finrank ℝ D : ℂ) *
        lightFrontLongitudinalFourier kPlus φ 0 := by
  have hLong : Integrable (lightFrontLongitudinalFourier kPlus φ) :=
    integrable_lightFrontLongitudinalFourier kPlus hφ
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  simp_rw [lightFrontFourier_eq_fourier kPlus _ hφ] at hFourier ⊢
  have hFreq : Integrable (𝓕 (lightFrontLongitudinalFourier kPlus φ)) :=
    (integrable_comp_smul_iff volume _ (inv_ne_zero h2π)).mp hFourier
  have h0 := hLong.fourierInv_fourier_eq hFreq hc
  rw [Real.fourierInv_apply_zero] at h0
  rw [Measure.integral_comp_inv_smul, abs_of_nonneg (by positivity), Complex.real_smul, h0,
    Complex.ofReal_pow]

end EpsilonEridani
