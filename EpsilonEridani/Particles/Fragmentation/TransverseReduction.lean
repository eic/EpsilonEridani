/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear.Fourier
public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Inversion
public import EpsilonEridani.Particles.Fragmentation.Correlator.Transverse
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bare transverse reduction of the quark fragmentation correlator

Integrating the light-front transform of the projected, gauge-dressed bilocal over transverse
momentum sets the transverse separation to zero. At `ω = 1/z`, the quark normalization weights
the spectral density by `z`. Transverse inversion uses a Lebesgue point at zero separation,
where continuity suffices. Longitudinal inversion then identifies the collinear density.

Interpreting the profile as a final-state sum requires integrability of the state pairing at
almost every separation. At zero transverse separation, the phase law, almost-everywhere
measurable frequency and integrable squared origin amplitude give this via
`FragCorrelator.integrable_lightConeProfile_integrand`. Almost-everywhere future-causal recoil
gives the spectral concentration for pointwise support via
`FragCorrelator.ae_one_le_spectralMeasure`.

See *Parton fragmentation functions*, arXiv:1607.02521, equations (8), (11), (13), (16) and (41).
The discussion after (41)–(43) describes how rapidity regularization changes the relation and
how ultraviolet divergences can arise. A subtracted, renormalized TMD needs a separate matching
argument.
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

/-- The real part of the light-front transform at `1/z` integrated against `d²k_T / (2π)²`,
with longitudinal normalization `1/(2π)` and quark weight `z`. The integral is totalized. -/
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
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    K.transverseIntegratedDensity_def μ e' ψ u z]
  simp_rw [K.lightFrontFourier_transverseProfile_eq_comp_changeFrame μ e ψ u e' z⁻¹]
  rw [MeasureTheory.integral_comp (e.changeFrame e')
    (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))]

variable (r : X → Lorentz.Vector) (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
  (hstate : Integrable (fun x => (K.stateWeight (amplitudeOfField ψ u) x : ℝ)) μ)

variable (hphase : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
  Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x))

include hr hphase in
/-- At zero transverse separation the light-cone phase law identifies the profile almost
everywhere with the reflected characteristic function. The integrals are totalized and converge
absolutely for finite spectral measures. -/
theorem transverseProfile_zero_ae_eq_charFun
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) :
    (fun s : ℝ => K.transverseProfile μ e ψ u (s, 0)) =ᵐ[volume]
      fun s => charFun (K.spectralMeasure μ r (amplitudeOfField ψ u)) (-s) := by
  filter_upwards [hphase] with s hs
  rw [K.transverseProfile_zero]
  apply K.lightConeProfile_eq_charFun μ r _ hr hA
  simpa only [amplitudeOfField_apply, zero_smul] using hs

include hr hphase in
/-- Transverse inversion identifies the bare transverse momentum integral with `z` times
`charFunDensity` of the collinear spectrum. For finite spectra with integrable characteristic
functions, `Measure.eq_withDensity_charFunDensity` identifies the Lebesgue density. -/
theorem transverseIntegratedDensity_eq_mul_charFunDensity
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) (z : ℝ)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hLebesgue : IsLebesguePoint volume
      (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z =
      z * (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    integral_lightFrontFourier z⁻¹ hφ hF hLebesgue, finrank_euclideanSpace_fin,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hline := K.transverseProfile_zero_ae_eq_charFun μ e ψ u r hr hphase hA
  rw [lightFrontLongitudinalFourier_eq_fourier, Real.fourier_congr_ae hline]
  rw [charFunDensity_eq_inv_two_pi_mul_re_fourier_charFun_comp_neg, div_eq_mul_inv, mul_assoc]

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
/-- At nonnegative fractions the totalized density is nonnegative by positivity of the spectrum
and transverse inversion. -/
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
/-- Concentration of the spectrum on `[1, ∞)` gives pointwise vanishing off `[0, 1]` by
transverse inversion in the integrable case. -/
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
/-- The transverse momentum integral agrees with the collinear density almost everywhere on
`(0, 1]`. Integrability of the zero-transverse slice gives absolute convergence of longitudinal
spectral inversion, while `hreg` supplies transverse inversion almost everywhere. -/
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
  have hneg : MeasurePreserving (fun s : ℝ => -s) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
  have hchar : Integrable (charFun ν) :=
    (hneg.integrable_comp_of_integrable hline).congr (by
      filter_upwards [hneg.quasiMeasurePreserving.ae
        (K.transverseProfile_zero_ae_eq_charFun μ e ψ u r hr hphase hA)] with s hs
      simpa only [Function.comp_apply, ν, neg_neg] using hs)
  have hD := K.collinearDensity_ae_eq_mul_charFunDensity μ r (amplitudeOfField ψ u) hchar
  filter_upwards [hD, hreg] with z hDz hzreg
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hphase hA z hφ
    hzreg.1 hzreg.2, hDz]

/-- The transverse density satisfies the fragmentation assumptions by pointwise support and
nonnegativity. At zero fraction the quark weight makes the density vanish. -/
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
  support h i z Q hz := by
    exact (C h i Q).transverseIntegratedDensity_eq_zero_of_notMem_Icc _ _ _ _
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
