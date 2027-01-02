/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Prod

/-!
# Transverse integration of the light-front Fourier transform

The light-front Fourier transform factors into a longitudinal integral and a transverse Fourier
transform by Tau Ceti's `Real.fourier_comp_addEquiv_symm_apply`. Transverse Fourier inversion
at zero separation relates the transverse momentum marginal to the collinear correlator.
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory
open scoped FourierTransform InnerProductSpace

/-- The light-front transform is the Euclidean product Fourier transform with longitudinal
frequency `-kPlus / (2π)` and transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier_withLp (kPlus : ℝ) (kT : Transverse)
    (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (φ ∘ WithLp.addEquiv 2 (ℝ × Transverse))
        (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT)) := by
  rw [lightFrontFourier_def, Real.fourier_eq',
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Transverse).symm.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Function.comp_apply,
    WithLp.addEquiv_apply, WithLp.prod_inner_apply, smul_eq_mul,
    Real.inner_apply, real_inner_smul_right, real_inner_comm z.2 kT]
  congr 3
  norm_cast
  field_simp [Real.pi_ne_zero]
  norm_num
  ring

/-- Almost-everywhere equal profiles have the same light-front Fourier transform. -/
theorem lightFrontFourier_congr_ae (kPlus : ℝ) (kT : Transverse)
    {φ ψ : ℝ × Transverse → ℂ} (h : φ =ᵐ[volume] ψ) :
    lightFrontFourier kPlus kT φ = lightFrontFourier kPlus kT ψ := by
  rw [lightFrontFourier_eq_fourier_withLp, lightFrontFourier_eq_fourier_withLp]
  apply Real.fourier_congr_ae
  have hLp := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Transverse
  exact hLp.quasiMeasurePreserving.ae_eq_comp h

/-- Almost-everywhere equal profiles have the same normalized Fourier transform. -/
theorem quarkCorrelatorFourier_congr_ae (kPlus : ℝ) (kT : Transverse)
    {φ ψ : ℝ × Transverse → ℂ} (h : φ =ᵐ[volume] ψ) :
    quarkCorrelatorFourier kPlus kT φ = quarkCorrelatorFourier kPlus kT ψ := by
  simp only [quarkCorrelatorFourier_def, lightFrontFourier_congr_ae kPlus kT h]

/-- The light-front transform is the transverse Fourier transform of the longitudinal integral,
evaluated at transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier (kPlus : ℝ) (kT : Transverse)
    {φ : ℝ × Transverse → ℂ} (hφ : Integrable φ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (fun zT => ∫ s : ℝ, Complex.exp (↑(kPlus * s) * Complex.I) * φ (s, zT))
        ((2 * Real.pi)⁻¹ • kT) := by
  rw [lightFrontFourier_eq_fourier_withLp]
  simpa only [WithLp.addEquiv_symm_apply, Real.fourier_neg_div_two_pi, smul_eq_mul] using
    Real.fourier_comp_addEquiv_symm_apply hφ (-(kPlus / (2 * Real.pi))) ((2 * Real.pi)⁻¹ • kT)

/-- Integrating over transverse parton momentum restricts the profile to zero transverse
separation. The factor `(2π)²` converts the transverse Fourier frequency to momentum. -/
theorem integral_lightFrontFourier (kPlus : ℝ) {φ : ℝ × Transverse → ℂ} (hφ : Integrable φ)
    (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (hc : ContinuousAt (fun zT => ∫ s : ℝ, Complex.exp (↑(kPlus * s) * Complex.I) * φ (s, zT))
      (0 : Transverse)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      ((2 * Real.pi : ℝ) ^ 2 : ℂ) * ∫ s : ℝ, Complex.exp (↑(kPlus * s) * Complex.I) * φ (s, 0) := by
  let longitudinal (zT : Transverse) := ∫ s : ℝ, Complex.exp (↑(kPlus * s) * Complex.I) * φ (s, zT)
  have hLong : Integrable longitudinal := by
    simpa only [Real.fourier_neg_div_two_pi, smul_eq_mul, longitudinal] using
      Real.integrable_fourier_fst hφ (-(kPlus / (2 * Real.pi)))
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  simp_rw [lightFrontFourier_eq_fourier kPlus _ hφ] at hFourier ⊢
  have hFreq : Integrable (𝓕 longitudinal) :=
    (integrable_comp_smul_iff volume _ (inv_ne_zero h2π)).mp hFourier
  have h0 := hLong.fourierInv_fourier_eq hFreq hc
  rw [Real.fourierInv_apply_zero] at h0
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_nonneg (sq_nonneg _), Complex.real_smul, h0]
  simp only [Complex.ofReal_pow, longitudinal]

end EpsilonEridani.Particles.Parton.GTMD
