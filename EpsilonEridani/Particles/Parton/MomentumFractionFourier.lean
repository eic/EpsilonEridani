/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Claude Code
-/
module

public import EpsilonEridani.Mathematics.Analysis.Distribution.TemperedDistributionExtensions
public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import EpsilonEridani.Mathematics.Analysis.Fourier.SchwartzExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform from light-cone separation to momentum fraction

A two-field light-cone correlator is the Fourier transform of a bilocal matrix element `P(s)` in
the light-cone separation `s`, with the phase `exp(i x s)` and the measure `ds/(4π)`:

`F(x) = (4π)⁻¹ ∫ ds exp(i x s) P(s)`.

This file defines this transform for an arbitrary profile `P : ℝ → ℂ`, and proves its linearity
and its behaviour under conjugation. The correlators of the individual operators, such as
`GPD.regularQuarkCorrelator`, are its values on their profiles, so that they share one
normalisation and one set of laws.

`temperedMomentumFractionFourier` is the same transform on tempered distributions, for profiles that
need not be integrable. On an integrable profile it is the function `momentumFractionFourier`
(`isRepresentedBy_temperedMomentumFractionFourier`). It turns the derivative in the light-cone
separation into the momentum fraction, `x F = i · (transform of P')`, for the distributional
derivative of any tempered profile (`smulLeftCLM_temperedMomentumFractionFourier`). A plane-wave
profile gives a delta distribution (`temperedMomentumFractionFourier_of_planeWave`).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton

open MeasureTheory
open scoped ComplexConjugate FourierTransform SchwartzMap

/-- The Fourier transform of a light-cone profile `P` at the momentum fraction `x`, with the phase
`exp(i x s)` and the measure `ds/(4π)` (`momentumFractionFourier_eq_integral`). It is `(4π)⁻¹` times
the inverse Fourier transform of `P` at `x/(2π)`. -/
def momentumFractionFourier (P : ℝ → ℂ) (x : ℝ) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ P (x / (2 * Real.pi))

theorem momentumFractionFourier_def (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier P x = (4 * (Real.pi : ℂ))⁻¹ * 𝓕⁻ P (x / (2 * Real.pi)) := (rfl)

/-- The transform to momentum fraction as an integral over the light-cone separation. -/
theorem momentumFractionFourier_eq_integral (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier P x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) * P s := by
  rw [momentumFractionFourier_def, Real.fourierInv_div_two_pi]
  simp only [smul_eq_mul, mul_comm x]

/-- The transform of the zero profile vanishes. -/
@[simp]
theorem momentumFractionFourier_zero (x : ℝ) : momentumFractionFourier 0 x = 0 := by
  simp [momentumFractionFourier_eq_integral]

/-- The transform is additive on integrable profiles. -/
theorem momentumFractionFourier_add {P Q : ℝ → ℂ} (hP : Integrable P) (hQ : Integrable Q) (x : ℝ) :
    momentumFractionFourier (P + Q) x =
      momentumFractionFourier P x + momentumFractionFourier Q x := by
  simp only [momentumFractionFourier_def, hP.fourierInv_add hQ, Pi.add_apply, mul_add]

/-- Rescaling a profile rescales its transform. -/
@[simp]
theorem momentumFractionFourier_smul (c : ℂ) (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier (c • P) x = c * momentumFractionFourier P x := by
  simp only [momentumFractionFourier_def, Real.fourierInv_const_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm c]

/-- The transform of the negative of a profile. -/
@[simp]
theorem momentumFractionFourier_neg (P : ℝ → ℂ) (x : ℝ) :
    momentumFractionFourier (-P) x = -momentumFractionFourier P x := by
  simp only [momentumFractionFourier_def, Real.fourierInv_neg, Pi.neg_apply, mul_neg]

/-- The transform of a difference of integrable profiles. -/
theorem momentumFractionFourier_sub {P Q : ℝ → ℂ} (hP : Integrable P) (hQ : Integrable Q) (x : ℝ) :
    momentumFractionFourier (P - Q) x =
      momentumFractionFourier P x - momentumFractionFourier Q x := by
  simp only [momentumFractionFourier_def, hP.fourierInv_sub hQ, Pi.sub_apply, mul_sub]

/-- Conjugating a profile and reflecting the light-cone separation conjugates the transform, at the
same momentum fraction. -/
theorem momentumFractionFourier_eq_conj_of_eq_conj_neg {P Q : ℝ → ℂ}
    (h : ∀ s, Q s = conj (P (-s))) (x : ℝ) :
    momentumFractionFourier Q x = conj (momentumFractionFourier P x) := by
  simp only [momentumFractionFourier_eq_integral, h, map_mul]
  congr 1
  · simp [map_ofNat]
  · apply integral_mul_conj_neg
    intro s
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_conj,
      Complex.ofReal_neg, neg_mul]

/-! ### Tempered profiles -/

/-- The transform from light-cone separation to momentum fraction on tempered distributions, with
the phase `exp(i x s)` and the measure `ds/(4π)`
(`temperedMomentumFractionFourier_apply_of_isRepresentedBy`). The inverse Fourier transform is
pulled back along `x ↦ x/(2π)`. In the pairing with a test function this rescales its argument by
`2π` and supplies the Jacobian `2π`, leaving the prefactor `1/2` from the measure `ds/(4π)`. -/
def temperedMomentumFractionFourier : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  (2 : ℂ)⁻¹ • (PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))))).comp
        (FourierTransform.fourierInvCLM ℂ 𝓢'(ℝ, ℂ))

/-- The transform of a tempered distribution is paired with a test function by rescaling its
argument by `2π` and applying the inverse Fourier transform. -/
theorem temperedMomentumFractionFourier_apply (D : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    temperedMomentumFractionFourier D φ =
      (2 : ℂ)⁻¹ * D (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) φ)) := (rfl)

/-- For a profile `P` integrable against Schwartz functions, the transform is paired with a test
function by integrating the latter against the phase `exp(i x s)` and the result against `P`. -/
theorem temperedMomentumFractionFourier_apply_of_isRepresentedBy {D : 𝓢'(ℝ, ℂ)} {P : ℝ → ℂ}
    (h : TemperedDistribution.IsRepresentedBy D P) (φ : 𝓢(ℝ, ℂ)) :
    temperedMomentumFractionFourier D φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s, (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) * P s := by
  rw [temperedMomentumFractionFourier_apply, h.apply_eq_integral]
  simp only [SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]
  ring

/-- Conjugating a profile and reflecting the light-cone separation conjugates the tempered
transform, paired with the conjugated test function. -/
theorem temperedMomentumFractionFourier_apply_eq_conj_of_eq_conj_neg {D D' : 𝓢'(ℝ, ℂ)}
    {P Q : ℝ → ℂ} (hD : TemperedDistribution.IsRepresentedBy D P)
    (hD' : TemperedDistribution.IsRepresentedBy D' Q) (h : ∀ s, Q s = conj (P (-s)))
    (φ : 𝓢(ℝ, ℂ)) :
    temperedMomentumFractionFourier D' φ = conj (temperedMomentumFractionFourier D
      (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) := by
  simp only [temperedMomentumFractionFourier_apply_of_isRepresentedBy hD,
    temperedMomentumFractionFourier_apply_of_isRepresentedBy hD', h, map_mul]
  congr 1
  · simp [map_ofNat]
  · apply integral_mul_conj_neg
    intro s
    rw [← integral_conj]
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_conj, Complex.ofReal_neg, neg_mul, Complex.conj_conj]

/-- The plane-wave profile `c exp(-i x₀ s)` represents a multiple of the Fourier transform of a
delta distribution. -/
theorem isRepresentedBy_planeWave (c : ℂ) (x₀ : ℝ) :
    TemperedDistribution.IsRepresentedBy
      (c • 𝓕 (TemperedDistribution.delta (x₀ / (2 * Real.pi)) : 𝓢'(ℝ, ℂ)))
      fun s : ℝ => c * Complex.exp (↑(-(x₀ * s)) * Complex.I) := by
  convert (TemperedDistribution.isRepresentedBy_fourier_delta (x₀ / (2 * Real.pi))).const_smul c
    using 1
  funext s
  rw [Pi.smul_apply, smul_eq_mul, Real.fourierChar_apply]
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

/-- **A plane-wave profile gives a sharp momentum fraction.** The transform of a distribution
represented by `c exp(-i x₀ s)` is the delta distribution at `x₀` with half the amplitude, from the
measure `ds/(4π)`. -/
theorem temperedMomentumFractionFourier_of_planeWave {D : 𝓢'(ℝ, ℂ)} {c : ℂ} {x₀ : ℝ}
    (h : TemperedDistribution.IsRepresentedBy D
      fun s : ℝ => c * Complex.exp (↑(-(x₀ * s)) * Complex.I)) :
    temperedMomentumFractionFourier D = ((2 : ℂ)⁻¹ * c) • TemperedDistribution.delta x₀ := by
  ext φ
  rw [h.unique (isRepresentedBy_planeWave c x₀), temperedMomentumFractionFourier_apply]
  simp only [smul_apply, TemperedDistribution.fourier_apply, TemperedDistribution.delta_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0, smul_eq_mul,
    mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_assoc]

/-- On an integrable profile `P` the transform is the ordinary function `momentumFractionFourier P`
of the momentum fraction. -/
theorem isRepresentedBy_temperedMomentumFractionFourier {D : 𝓢'(ℝ, ℂ)} {P : ℝ → ℂ}
    (h : TemperedDistribution.IsRepresentedBy D P) (hP : Integrable P) :
    TemperedDistribution.IsRepresentedBy (temperedMomentumFractionFourier D)
      (momentumFractionFourier P) := by
  refine TemperedDistribution.isRepresentedBy_iff.2 fun φ => ?_
  have hb (x : ℝ) : ‖momentumFractionFourier P x‖ ≤ ‖(4 * (Real.pi : ℂ))⁻¹‖ * ∫ s, ‖P s‖ := by
    rw [momentumFractionFourier_eq_integral, norm_mul]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hP.norm ?_) (norm_nonneg _)
    exact .of_forall fun s => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hc : Continuous (momentumFractionFourier P) := by
    simp only [funext (momentumFractionFourier_def P)]
    exact ((hP.continuous_fourierInv).comp (continuous_id.div_const _)).const_mul _
  refine ⟨by simpa only [smul_eq_mul] using
    φ.integrable.mul_bdd hc.aestronglyMeasurable (.of_forall hb), ?_⟩
  -- The inverse Fourier transform is self-dual; then rescale the variable by `2π`.
  let R := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity)) : ℝ ≃L[ℝ] ℝ) φ
  have hR (x : ℝ) : R x = φ (2 * Real.pi * x) := by
    simp only [R, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
  have hself := (R.integrable (μ := volume)).integral_bilin_fourierInv_eq hP
    (ContinuousLinearMap.mul ℂ ℂ)
  have hscale := Measure.integral_comp_mul_left (fun x => φ x * 𝓕⁻ P (x / (2 * Real.pi)))
    (2 * Real.pi)
  simp only [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', ← hR, abs_of_pos
    (inv_pos.2 Real.two_pi_pos), Complex.real_smul] at hscale
  simp only [ContinuousLinearMap.mul_apply', hscale, ← SchwartzMap.fourierInv_coe] at hself
  rw [temperedMomentumFractionFourier_apply, h.apply_eq_integral]
  simp only [smul_eq_mul, momentumFractionFourier_def, mul_left_comm (φ _), integral_const_mul]
  rw [hself]
  push_cast
  ring

/-- **The derivative along the light cone becomes the momentum fraction.** Multiplying the transform
of a tempered distribution by `x` gives `i` times the transform of its distributional derivative. -/
theorem smulLeftCLM_temperedMomentumFractionFourier (D : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (temperedMomentumFractionFourier D) =
      Complex.I • temperedMomentumFractionFourier (TemperedDistribution.derivCLM ℂ D) := by
  ext φ
  have hx : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  let R := SchwartzMap.compCLMOfContinuousLinearEquiv (F := ℂ) ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity)) : ℝ ≃L[ℝ] ℝ)
  have h : 𝓕⁻ (R (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) φ)) =
      Complex.I • -SchwartzMap.derivCLM ℂ ℂ (𝓕⁻ (R φ)) := by
    ext s
    have hd : deriv (𝓕⁻ (R φ) : 𝓢(ℝ, ℂ)) s = (2 * (Real.pi : ℂ))⁻¹ * (Complex.I *
        ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)) :=
      (((φ.hasDerivAt_integral_cexp_mul_I_mul s).const_mul
        (2 * (Real.pi : ℂ))⁻¹).congr_of_eventuallyEq
        (.of_forall φ.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply)).deriv
    rw [SchwartzMap.fourierInv_compCLMOfContinuousLinearEquiv_two_pi_apply]
    simp only [smul_apply, neg_apply, SchwartzMap.derivCLM_apply, hd,
      SchwartzMap.smulLeftCLM_apply_apply hx, smul_eq_mul]
    linear_combination ((2 * (Real.pi : ℂ))⁻¹ *
      ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * ((x : ℂ) * φ x)) * Complex.I_mul_I
  rw [TemperedDistribution.smulLeftCLM_apply_apply, smul_apply,
    temperedMomentumFractionFourier_apply, temperedMomentumFractionFourier_apply,
    TemperedDistribution.derivCLM_apply_apply, h, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end EpsilonEridani.Particles.Parton
