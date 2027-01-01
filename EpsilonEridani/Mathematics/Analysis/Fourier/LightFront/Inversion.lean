/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.Analysis.Fourier.Prod

/-!
# Transverse inversion of the light-front Fourier transform

For an integrable profile, the light-front Fourier transform is the transverse transform of
the longitudinal slice, by Tau Ceti's `Real.fourier_comp_addEquiv_symm_apply`. Fourier inversion
then evaluates the transverse momentum integral at zero transverse separation.
-/

public section

namespace EpsilonEridani

open Filter MeasureTheory
open scoped Topology
open scoped FourierTransform

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The longitudinal transform of an integrable profile is integrable in the transverse
separation at each longitudinal frequency. -/
theorem integrable_lightFrontLongitudinalFourier (ω : ℝ)
    {φ : ℝ × D → F} (hφ : Integrable φ) :
    Integrable (lightFrontLongitudinalFourier ω φ) := by
  simpa only [← lightFrontLongitudinalFourier_def] using
    Real.integrable_fourier_fst hφ (-(ω / (2 * Real.pi)))

/-- For an integrable profile, the light-front transform is the transverse Fourier transform
of the longitudinal transform, evaluated at transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier (kPlus : ℝ) (kT : D)
    {φ : ℝ × D → F} (hφ : Integrable φ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (lightFrontLongitudinalFourier kPlus φ) ((2 * Real.pi)⁻¹ • kT) := by
  rw [lightFrontFourier_eq_fourier_withLp]
  simpa only [WithLp.addEquiv_symm_apply, ← lightFrontLongitudinalFourier_def] using
    Real.fourier_comp_addEquiv_symm_apply hφ (-(kPlus / (2 * Real.pi))) ((2 * Real.pi)⁻¹ • kT)

/-- The value of a profile at `x` is a Lebesgue value if its mean norm deviation with respect
to the ambient measure over balls centered at `x` tends to zero as their radius tends to zero
from above. -/
def IsLebesguePoint {A : Type*} [PseudoMetricSpace A] [MeasureSpace A]
    (g : A → F) (x : A) : Prop :=
  Tendsto (fun r => ⨍ b in Metric.ball x r, ‖g b - g x‖) (𝓝[>] 0) (𝓝 0)

/-- Integrating over transverse parton momentum evaluates the longitudinal transform at zero
transverse separation. The profile and transverse Fourier slice must be integrable, and zero
must be a Lebesgue point of the longitudinal transform. The factor `(2π) ^ finrank ℝ D`
converts transverse Fourier frequency to momentum. -/
theorem integral_lightFrontFourier [CompleteSpace F] (kPlus : ℝ) {φ : ℝ × D → F}
    (hφ : Integrable φ) (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (h0 : IsLebesguePoint (lightFrontLongitudinalFourier kPlus φ) (0 : D)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      (2 * Real.pi) ^ Module.finrank ℝ D • lightFrontLongitudinalFourier kPlus φ 0 := by
  have hLong : Integrable (lightFrontLongitudinalFourier kPlus φ) :=
    integrable_lightFrontLongitudinalFourier kPlus hφ
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  simp_rw [lightFrontFourier_eq_fourier kPlus _ hφ] at hFourier ⊢
  have hFreq : Integrable (𝓕 (lightFrontLongitudinalFourier kPlus φ)) :=
    (integrable_comp_smul_iff volume _ (inv_ne_zero h2π)).mp hFourier
  have hinv := hLong.fourierInv_fourier_eq_of_tendsto_average_norm_sub hFreq h0
  rw [Real.fourierInv_apply_zero] at hinv
  rw [Measure.integral_comp_inv_smul_of_nonneg _ (hR := by positivity), hinv]

/-- Continuity of the longitudinal transform at zero suffices for transverse inversion. -/
theorem integral_lightFrontFourier_of_continuousAt [CompleteSpace F] (kPlus : ℝ) {φ : ℝ × D → F}
    (hφ : Integrable φ) (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (hc : ContinuousAt (lightFrontLongitudinalFourier kPlus φ) (0 : D)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      (2 * Real.pi) ^ Module.finrank ℝ D • lightFrontLongitudinalFourier kPlus φ 0 :=
  integral_lightFrontFourier kPlus hφ hFourier (hc.tendsto_setAverage_ball_norm_sub volume)

end EpsilonEridani
