/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
import Mathlib.Analysis.Fourier.Inversion

/-!
# Transverse integration of the light-front Fourier transform

The transverse-momentum integral evaluates the longitudinal Fourier transform of the
profile at zero transverse separation. In the light-front phase convention this uses the
measure `d²k_T / (2π)²`. The transverse inversion uses Mathlib's
`MeasureTheory.Integrable.fourierInv_fourier_eq`.
-/

public section

open MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace EpsilonEridani.Particles.Parton.GTMD

/-- Multiplication by the unit-modulus longitudinal Fourier phase preserves integrability
of a light-front profile. -/
theorem integrable_longitudinalPhase_mul (φ : ℝ × Transverse → ℂ)
    (hφ : Integrable φ) (ω : ℝ) :
    Integrable (fun p : ℝ × Transverse => Complex.exp (↑(ω * p.1) * Complex.I) * φ p) :=
  hφ.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun p => by
    simp only [Complex.norm_exp_ofReal_mul_I, le_refl])

/-- At fixed longitudinal frequency, the light-front transform is the transverse Fourier
transform of the longitudinal integral, with the transverse frequency rescaled by `2π`. -/
theorem lightFrontFourier_two_pi_smul (φ : ℝ × Transverse → ℂ) (hφ : Integrable φ)
    (ω : ℝ) (k : Transverse) :
    lightFrontFourier ω ((2 * Real.pi) • k) φ =
      𝓕 (fun b : Transverse => ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * φ (s, b)) k := by
  have hphase : ∀ (s : ℝ) (b : Transverse),
      Complex.exp (↑(ω * s - ⟪(2 * Real.pi) • k, b⟫_ℝ) * Complex.I) =
        Complex.exp (↑(-2 * (Real.pi * ⟪b, k⟫_ℝ)) * Complex.I) *
          Complex.exp (↑(ω * s) * Complex.I) := by
    intro s b
    rw [real_inner_smul_left, real_inner_comm k b, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [Real.fourier_eq', lightFrontFourier_def, Measure.volume_eq_prod]
  simp only [hphase, smul_eq_mul, mul_assoc]
  rw [integral_prod_symm]
  · simp only [integral_const_mul]
  · exact (integrable_longitudinalPhase_mul φ hφ ω).bdd_mul (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun p => by
        simp only [Complex.norm_exp_ofReal_mul_I, le_refl])

/-- Integrating the light-front transform in transverse momentum with measure
`d²k_T / (2π)²` gives the longitudinal transform at zero transverse separation. -/
theorem inv_two_pi_sq_smul_integral_lightFrontFourier
    (φ : ℝ × Transverse → ℂ) (hφ : Integrable φ) (ω : ℝ)
    (hF : Integrable fun k : Transverse => lightFrontFourier ω k φ)
    (hc : ContinuousAt (fun b : Transverse =>
      ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * φ (s, b)) 0) :
    ((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse, lightFrontFourier ω k φ) =
      ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * φ (s, 0) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hdim : Module.finrank ℝ Transverse = 2 := by simp [Transverse]
  have hscale := Measure.integral_comp_smul_of_nonneg volume (fun k : Transverse =>
    lightFrontFourier ω k φ) (2 * Real.pi) (hR := hπ.le)
  rw [hdim] at hscale
  rw [← hscale]
  simp_rw [lightFrontFourier_two_pi_smul φ hφ]
  have hg := integrable_longitudinalPhase_mul φ hφ ω
  have hscaled := (integrable_comp_smul_iff volume _ hπ.ne').2 hF
  simp_rw [lightFrontFourier_two_pi_smul φ hφ] at hscaled
  have he := hg.integral_prod_right.fourierInv_fourier_eq hscaled hc
  simpa [Real.fourierInv_eq'] using he

end EpsilonEridani.Particles.Parton.GTMD
