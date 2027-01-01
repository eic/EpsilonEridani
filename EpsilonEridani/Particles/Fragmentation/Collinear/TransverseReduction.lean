/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear.Fourier
public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Inversion
public import EpsilonEridani.Particles.Fragmentation.Correlator.Transverse
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Bare transverse reduction of the quark fragmentation correlator

Transverse inversion of the projected, gauge-dressed bilocal requires an integrable profile,
an integrable transverse Fourier slice and a Lebesgue point of the longitudinal transform at
zero. Continuity at zero supplies the Lebesgue point. At frequency `1/z`, the result is weighted
by `z`. The light-cone phase, measurable frequency, integrable state weights and an integrable
zero-transverse profile then give the collinear density almost everywhere on `(0, 1]`.

The state pairing must be integrable at almost every separation to give a convergent final-state
sum. At zero transverse separation this follows from `integrable_lightConeProfile_integrand`.
Future-causal recoil gives the spectral concentration via `ae_one_le_spectralMeasure`.

See *Parton fragmentation functions*, arXiv:1607.02521, equations (8), (11), (13), (16) and (41).
The discussion after (41)–(43) explains the role of rapidity regularization and ultraviolet
divergences. A subtracted, renormalized TMD requires a separate matching argument.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

open Lorentz.Vector

local notation "Transverse" => EuclideanSpace ℝ (Fin 2)

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : TransverseFrame K.lightConeDirection K.momentum)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- The totalized transverse momentum integral at `1/z`, normalized by `z/(2π)³`. -/
def transverseIntegratedDensity (z : ℝ) : ℝ :=
  (z / (2 * Real.pi)) *
    (((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse,
      lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))).re

/-- The formula for the transverse momentum integral in terms of the light-front transform. -/
theorem transverseIntegratedDensity_def (z : ℝ) :
    K.transverseIntegratedDensity μ e ψ u z =
      (z / (2 * Real.pi)) *
        (((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse,
          lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))).re := (rfl)

/-- The totalized transverse momentum integral vanishes for a nonintegrable Fourier slice. -/
theorem transverseIntegratedDensity_eq_zero_of_not_integrable_slice (z : ℝ)
    (hF : ¬ Integrable (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))) :
    K.transverseIntegratedDensity μ e ψ u z = 0 := by
  simp [transverseIntegratedDensity_def, integral_undef hF]

/-- A nonintegrable full profile has zero light-front transform, hence zero integrated density. -/
theorem transverseIntegratedDensity_eq_zero_of_not_integrable (z : ℝ)
    (hφ : ¬ Integrable (K.transverseProfile μ e ψ u)) :
    K.transverseIntegratedDensity μ e ψ u z = 0 := by
  simp [transverseIntegratedDensity_def, lightFrontFourier_eq_zero_of_not_integrable hφ]

/-- The integrated density is measurable in the fraction. -/
@[fun_prop]
theorem measurable_transverseIntegratedDensity :
    Measurable (K.transverseIntegratedDensity μ e ψ u) := by
  have hcont := continuous_lightFrontFourier (K.transverseProfile μ e ψ u)
  have hm := hcont.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Transverse))
  have hre := Complex.continuous_re.measurable.comp (hm.measurable.comp measurable_inv)
  unfold transverseIntegratedDensity
  simpa only [Complex.smul_re, smul_eq_mul, Function.comp_apply, id_eq] using
    (measurable_id.div_const (2 * Real.pi)).fun_mul (hre.const_mul ((2 * Real.pi) ^ 2)⁻¹)

/-- The quark weight makes the transverse density vanish at zero fraction. -/
@[simp]
theorem transverseIntegratedDensity_zero : K.transverseIntegratedDensity μ e ψ u 0 = 0 := by
  simp [transverseIntegratedDensity_def]

/-- The transverse momentum integral is independent of the orthonormal frame. -/
theorem transverseIntegratedDensity_eq_of_frame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (z : ℝ) :
    K.transverseIntegratedDensity μ e ψ u z = K.transverseIntegratedDensity μ e' ψ u z := by
  simp_rw [transverseIntegratedDensity_def,
    K.lightFrontFourier_transverseProfile_eq_comp_changeFrame μ e ψ u e' z⁻¹]
  rw [MeasureTheory.integral_comp (e.changeFrame e')
    (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))]

variable (r : X → Lorentz.Vector) (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
  (hstate : Integrable (fun x => (K.stateWeight (amplitudeOfField ψ u) x : ℝ)) μ)

variable (hphase : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
  Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x))

include hr hphase in
/-- For an integrable profile and Fourier slice with the stated Lebesgue point, transverse
inversion gives `z` times the spectral inversion density, using the light-cone phase law and
almost-everywhere measurable frequency and state weights. -/
theorem transverseIntegratedDensity_eq_mul_charFunDensity
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) (z : ℝ)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hLebesgue : IsLebesguePoint volume
      (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z =
      z * (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  rw [transverseIntegratedDensity_def, integral_lightFrontFourier z⁻¹ hφ hF hLebesgue,
    finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
    lightFrontLongitudinalFourier_eq_fourier,
    Real.fourier_congr_ae (K.transverseProfile_zero_ae_eq_charFun μ e ψ u r hr hphase hA),
    charFunDensity_eq_inv_two_pi_mul_re_fourier_charFun_comp_neg, div_eq_mul_inv, mul_assoc]

include hr hphase in
private theorem transverseIntegratedDensity_eq_zero_or_eq_mul_charFunDensity
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) (z : ℝ)
    (hLebesgue : Integrable (K.transverseProfile μ e ψ u) →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) →
      IsLebesguePoint volume (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z = 0 ∨
      K.transverseIntegratedDensity μ e ψ u z =
        z * (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  by_cases hφ : Integrable (K.transverseProfile μ e ψ u)
  · by_cases hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)
    · exact Or.inr (K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hphase
        hA z hφ hF (hLebesgue hφ hF))
    · exact Or.inl (K.transverseIntegratedDensity_eq_zero_of_not_integrable_slice μ e ψ u z hF)
  · exact Or.inl (K.transverseIntegratedDensity_eq_zero_of_not_integrable μ e ψ u z hφ)

include hr hphase in
/-- At nonnegative fractions the totalized density is nonnegative. For integrable profiles and
Fourier slices this uses the Lebesgue point, the phase law and measurable frequency and weights. -/
theorem transverseIntegratedDensity_nonneg
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) {z : ℝ} (hz : 0 ≤ z)
    (hLebesgue : Integrable (K.transverseProfile μ e ψ u) →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) →
      IsLebesguePoint volume (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    0 ≤ K.transverseIntegratedDensity μ e ψ u z := by
  rcases K.transverseIntegratedDensity_eq_zero_or_eq_mul_charFunDensity μ e ψ u r hr hphase
      hA z hLebesgue with hzero | hdensity
  · rw [hzero]
  · rw [hdensity]
    exact mul_nonneg hz (Measure.charFunDensity_nonneg _)

include hr hphase in
/-- Spectral concentration on `[1, ∞)` gives vanishing off `[0, 1]`. For integrable profiles and
Fourier slices this uses the Lebesgue point, the phase law and measurable frequency and weights. -/
theorem transverseIntegratedDensity_eq_zero_of_notMem_Icc
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ)
    (hspectrum : ∀ᵐ ω ∂K.spectralMeasure μ r (amplitudeOfField ψ u), 1 ≤ ω)
    {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1)
    (hLebesgue : Integrable (K.transverseProfile μ e ψ u) →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) →
      IsLebesguePoint volume (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z = 0 := by
  rcases K.transverseIntegratedDensity_eq_zero_or_eq_mul_charFunDensity μ e ψ u r hr hphase
      hA z hLebesgue with hzero | hdensity
  · exact hzero
  simp only [mem_Icc, not_and_or, not_le] at hz
  have hnull : K.spectralMeasure μ r (amplitudeOfField ψ u) (Iio (1 : ℝ)) = 0 := by
    simpa only [ae_iff, not_le, Iio_def] using hspectrum
  have hzero : (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ = 0 := by
    by_contra hne
    exact Measure.subset_compl_support_of_isOpen isOpen_Iio hnull
      (inv_lt_one_iff₀.mpr (hz.imp le_of_lt id)) (support_charFunDensity_subset hne)
  rw [hdensity, hzero, mul_zero]

include hr hstate hphase in
/-- The transverse integral equals the collinear density almost everywhere on `(0, 1]`.
The phase law and measurable frequency identify the zero-transverse slice. Its integrability
and the integrable state weights give longitudinal inversion. Full-profile integrability and
`hreg` give transverse inversion almost everywhere. -/
theorem transverseIntegratedDensity_ae_eq_collinearDensity
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hreg : ∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 1),
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) ∧
      IsLebesguePoint volume (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      K.collinearDensity μ r (amplitudeOfField ψ u) := by
  let ν := K.spectralMeasure μ r (amplitudeOfField ψ u)
  have : IsFiniteMeasure ν :=
    (K.isFiniteMeasure_spectralMeasure_iff μ r _ hr).mpr <|
      hasFiniteIntegral_iff_ofNNReal.mp hstate.hasFiniteIntegral
  have hA := aemeasurable_coe_nnreal_real_iff.mp hstate.aemeasurable
  have hline' := hline.congr (K.transverseProfile_zero_ae_eq_charFun μ e ψ u r hr hphase hA)
  have hchar : Integrable (charFun ν) := by simpa only [ν, neg_neg] using hline'.comp_neg
  have hD := K.collinearDensity_ae_eq_mul_charFunDensity μ r (amplitudeOfField ψ u) hchar
  filter_upwards [hD, hreg] with z hDz hzreg
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hphase hA z hφ
    hzreg.1 hzreg.2, hDz]

/-- The transverse density satisfies the fragmentation assumptions given measurable frequencies
and weights, spectral concentration on `[1, ∞)` and the phase law. At nonzero fractions the
Lebesgue point is required when the profile and Fourier slice are integrable. At zero the
quark weight makes the density vanish. -/
theorem assumptions_transverseIntegratedDensity {Hadr Flav : Type}
    (C : Hadr → Flav → ℝ → FragCorrelator Hadr Flav)
    (m : Hadr → Flav → ℝ → Measure X)
    (p : Hadr → Flav → ℝ → X → Lorentz.Vector)
    (frame : ∀ h i Q, TransverseFrame (C h i Q).lightConeDirection (C h i Q).momentum)
    (field : FragCorrelator Hadr Flav → Lorentz.Vector → H →ₗ[ℂ] E)
    (states : Hadr → Flav → ℝ → X → H)
    (hfreq : ∀ h i Q, AEMeasurable (fun x => (C h i Q).frequency (p h i Q x)) (m h i Q))
    (hstate : ∀ h i Q, AEMeasurable
      ((C h i Q).stateWeight (amplitudeOfField field (states h i Q))) (m h i Q))
    (hspectrum : ∀ h i Q, ∀ᵐ ω ∂(C h i Q).spectralMeasure (m h i Q) (p h i Q)
      (amplitudeOfField field (states h i Q)), 1 ≤ ω)
    (htranslation : ∀ h i Q, ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂m h i Q,
      field (C h i Q) (s • (C h i Q).lightConeDirection) (states h i Q x) =
        Complex.exp (↑(-s * (C h i Q).frequency (p h i Q x)) * Complex.I) •
          field (C h i Q) 0 (states h i Q x))
    (hinversion : ∀ h i Q (z : ℝ), z ≠ 0 →
      Integrable ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q)) →
      (Integrable fun k => lightFrontFourier z⁻¹ k
        ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q))) →
      IsLebesguePoint volume (lightFrontLongitudinalFourier z⁻¹
        ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q))) 0) :
    Assumptions (fun h i z Q =>
      (C h i Q).transverseIntegratedDensity (m h i Q) (frame h i Q) field (states h i Q) z) where
  support h i z Q hz := (C h i Q).transverseIntegratedDensity_eq_zero_of_notMem_Icc _ _ _ _
    (p h i Q) (hfreq h i Q) (htranslation h i Q) (hstate h i Q) (hspectrum h i Q)
    (by grind) (hinversion h i Q z (by grind))
  nonneg h i z Q hz _ := by
    by_cases hz0 : z = 0
    · simp [hz0]
    exact (C h i Q).transverseIntegratedDensity_nonneg _ _ _ _
      (p h i Q) (hfreq h i Q) (htranslation h i Q) (hstate h i Q)
      hz (hinversion h i Q z hz0)

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
