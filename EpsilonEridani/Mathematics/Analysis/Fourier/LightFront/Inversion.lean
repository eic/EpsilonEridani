/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Longitudinal
public import EpsilonEridani.Mathematics.MeasureTheory.Covering.LebesguePoint
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L1Inversion

/-!
# Transverse inversion of the light-front Fourier transform

For an integrable profile, the light-front Fourier transform is the transverse transform of
the longitudinal Fourier transform `lightFrontLongitudinalFourier`, by TauCeti's
`Real.fourier_comp_addEquiv_symm_apply`. Fourier inversion at a Lebesgue point uses TauCeti's
`MeasureTheory.Integrable.fourierInv_fourier_eq_of_tendsto_average_norm_sub`. It evaluates
the transverse momentum integral at zero transverse separation when the transverse
Fourier slice is integrable and zero is a Lebesgue point of the longitudinal transform.
-/

public section

namespace EpsilonEridani

open Filter MeasureTheory Metric
open scoped Topology
open scoped FourierTransform

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- Integrating over transverse parton momentum evaluates the longitudinal transform at zero
transverse separation. The profile and transverse Fourier slice must be integrable, and zero
must be a Lebesgue point of the longitudinal transform. The factor `(2π) ^ finrank ℝ D`
converts transverse Fourier frequency to momentum. -/
theorem integral_lightFrontFourier [CompleteSpace F] (kPlus : ℝ) {φ : ℝ × D → F}
    (hφ : Integrable φ) (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (h0 : IsLebesguePoint volume (lightFrontLongitudinalFourier kPlus φ) (0 : D)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      (2 * Real.pi) ^ Module.finrank ℝ D • lightFrontLongitudinalFourier kPlus φ 0 := by
  have hLong : Integrable (lightFrontLongitudinalFourier kPlus φ) :=
    integrable_lightFrontLongitudinalFourier volume kPlus
      (by simpa [Measure.volume_eq_prod] using hφ)
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  simp_rw [lightFrontFourier_eq_fourier kPlus _ hφ] at hFourier ⊢
  have hFreq : Integrable (𝓕 (lightFrontLongitudinalFourier kPlus φ)) :=
    (integrable_comp_smul_iff volume _ (inv_ne_zero h2π)).mp hFourier
  have hinv := hLong.fourierInv_fourier_eq_of_tendsto_average_norm_sub hFreq
    (isLebesguePoint_iff.mp h0).2
  rw [Real.fourierInv_apply_zero] at hinv
  rw [Measure.integral_comp_inv_smul_of_nonneg _ (hR := by positivity), hinv]

/-- For an integrable profile, continuity of its longitudinal transform at zero gives
the Lebesgue point used in transverse inversion. -/
theorem isLebesguePoint_lightFrontLongitudinalFourier_of_continuousAt (kPlus : ℝ)
    {φ : ℝ × D → F} (hφ : Integrable φ)
    (hc : ContinuousAt (lightFrontLongitudinalFourier kPlus φ) (0 : D)) :
    IsLebesguePoint volume (lightFrontLongitudinalFourier kPlus φ) 0 := by
  apply hc.isLebesguePoint
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine ⟨?_, measure_ball_pos volume _ hr, measure_ball_lt_top⟩
  exact (integrable_lightFrontLongitudinalFourier volume kPlus
    (by simpa [Measure.volume_eq_prod] using hφ)).integrableOn

/-- If the profile and transverse Fourier slice are integrable and the longitudinal transform
is continuous at zero, integrating over transverse momentum gives the longitudinal transform at
zero transverse separation multiplied by `(2π) ^ finrank ℝ D`. -/
theorem integral_lightFrontFourier_of_continuousAt [CompleteSpace F] (kPlus : ℝ) {φ : ℝ × D → F}
    (hφ : Integrable φ) (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (hc : ContinuousAt (lightFrontLongitudinalFourier kPlus φ) (0 : D)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      (2 * Real.pi) ^ Module.finrank ℝ D • lightFrontLongitudinalFourier kPlus φ 0 := by
  exact integral_lightFrontFourier kPlus hφ hFourier
    (isLebesguePoint_lightFrontLongitudinalFourier_of_continuousAt kPlus hφ hc)

end EpsilonEridani
