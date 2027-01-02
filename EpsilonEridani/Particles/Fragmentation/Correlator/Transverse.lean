/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Correlator.Basic
public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Longitudinal
public import EpsilonEridani.Mathematics.MeasureTheory.Covering.LebesguePoint
public import EpsilonEridani.Relativity.TransverseFrame
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Transverse profiles of fragmentation correlators

The light-front bilocal pairs projected field amplitudes at the origin and at light-front
separation. Changing the transverse frame reparametrizes the profile and its transform.
`FragCorrelator.transverseIntegratedDensity` integrates the bare quark density over transverse
momentum with the normalization of [Metz and Vossen, arXiv:1607.02521](https://arxiv.org/abs/1607.02521).
`Collinear.TransverseReduction` identifies this integral with the collinear density almost
everywhere on `(0, 1]`. In addition to transverse inversion, the proof uses the light-cone phase
law, almost-everywhere measurable frequency, integrable origin weights, and an integrable
zero-transverse slice.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

open Lorentz.Vector

local notation "Transverse" => EuclideanSpace ℝ (Fin 2)

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : TransverseFrame K.lightConeDirection K.momentum)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- The state integral of the projected field pairing at separation
`s • K.lightConeDirection + e.toLinearEquiv b`. It gives the final-state sum wherever the pairing
is integrable, with gauge dressing supplied by the field. -/
def transverseProfile (p : ℝ × Transverse) : ℂ :=
  ∫ x, ⟪ψ K 0 (u x),
    ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ ∂μ

/-- The state integral defining the transverse bilocal. -/
theorem transverseProfile_apply (s : ℝ) (b : Transverse) :
    K.transverseProfile μ e ψ u (s, b) =
      ∫ x, ⟪ψ K 0 (u x),
        ψ K (s • K.lightConeDirection + e.toLinearEquiv b) (u x)⟫_ℂ ∂μ := (rfl)

/-- The profile in `e'` is the profile in `e` after changing transverse coordinates. -/
theorem transverseProfile_eq_comp_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) :
    K.transverseProfile μ e' ψ u =
      fun p => K.transverseProfile μ e ψ u (p.1, e.changeFrame e' p.2) := by
  funext ⟨s, b⟩
  simp only [transverseProfile_apply, TransverseFrame.toLinearEquiv_changeFrame]

/-- The full profile is integrable in either frame under the same hypothesis. -/
theorem integrable_transverseProfile_iff_of_frame
    (e' : TransverseFrame K.lightConeDirection K.momentum) :
    Integrable (K.transverseProfile μ e' ψ u) ↔ Integrable (K.transverseProfile μ e ψ u) := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', Measure.volume_eq_prod]
  exact (e.changeFrame e').integrable_comp_prodMap_id_iff volume

/-- The transform in `e'` equals the transform in `e` at the corresponding momentum. -/
theorem lightFrontFourier_transverseProfile_eq_comp_changeFrame_apply
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) (k : Transverse) :
    lightFrontFourier ω k (K.transverseProfile μ e' ψ u) =
      lightFrontFourier ω (e.changeFrame e' k) (K.transverseProfile μ e ψ u) := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontFourier_comp_linearIsometry]

/-- Integrability of a transverse Fourier slice is independent of the frame. -/
theorem integrable_lightFrontFourier_transverseProfile_iff_of_frame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    (Integrable fun k => lightFrontFourier ω k (K.transverseProfile μ e' ψ u)) ↔
      (Integrable fun k => lightFrontFourier ω k (K.transverseProfile μ e ψ u)) := by
  simp_rw [K.lightFrontFourier_transverseProfile_eq_comp_changeFrame_apply μ e ψ u e' ω]
  exact MeasureTheory.integrable_comp (e.changeFrame e')
    (fun k => lightFrontFourier ω k (K.transverseProfile μ e ψ u))

/-- Continuity of the longitudinal Fourier integral at zero transverse separation is independent
of the frame. -/
theorem continuousAt_lightFrontLongitudinalFourier_transverseProfile_iff_of_frame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    ContinuousAt (lightFrontLongitudinalFourier ω (K.transverseProfile μ e' ψ u)) 0 ↔
      ContinuousAt (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0 := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontLongitudinalFourier_comp]
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, map_zero] using
    (e.changeFrame e').toHomeomorph.isOpenQuotientMap.continuousAt_comp_iff
      (g := lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u))
      (x := (0 : Transverse))

/-- The Lebesgue-point condition for transverse inversion is independent of the frame. -/
theorem isLebesguePoint_lightFrontLongitudinalFourier_transverseProfile_iff_of_frame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    IsLebesguePoint volume (lightFrontLongitudinalFourier ω (K.transverseProfile μ e' ψ u)) 0 ↔
      IsLebesguePoint volume (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0 := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontLongitudinalFourier_comp]
  simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, map_zero] using
    (e.changeFrame e').toIsometryEquiv.isLebesguePoint_comp_iff
      (by simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, one_smul] using
        (e.changeFrame e').measurePreserving.map_eq) one_ne_zero ENNReal.one_ne_top
      (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0

/-- At zero transverse separation the bilocal is the light-cone state integral. -/
@[simp]
theorem transverseProfile_mk_zero (s : ℝ) :
    K.transverseProfile μ e ψ u (s, 0) =
      K.lightConeProfile μ (amplitudeOfField ψ u) s := by
  simp [transverseProfile_apply, lightConeProfile_def]

/-- With the phase law and almost-everywhere measurable frequency and state weights, the
zero-transverse profile equals the reflected characteristic function almost everywhere. -/
theorem transverseProfile_mk_zero_ae_eq_charFun
    (r : X → Lorentz.Vector) (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hphase : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x))
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) :
    (fun s : ℝ => K.transverseProfile μ e ψ u (s, 0)) =ᵐ[volume]
      fun s => charFun (K.spectralMeasure μ r (amplitudeOfField ψ u)) (-s) := by
  filter_upwards [hphase] with s hs
  rw [K.transverseProfile_mk_zero]
  apply K.lightConeProfile_eq_charFun μ r _ hr hA
  simpa only [amplitudeOfField_apply, zero_smul] using hs

/-- The bare transverse-momentum-integrated quark fragmentation density at longitudinal
frequency `1/z`. The real part carries the quark weight `z`, the longitudinal factor `1/(2π)`,
and the transverse measure `d²k_T/(2π)²`. It vanishes when the transverse Fourier slice is
not integrable. -/
def transverseIntegratedDensity (z : ℝ) : ℝ :=
  (z / (2 * Real.pi)) *
    (((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse,
      lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))).re

/-- The normalized real part of the transverse integral of the light-front transform. -/
theorem transverseIntegratedDensity_def (z : ℝ) :
    K.transverseIntegratedDensity μ e ψ u z =
      (z / (2 * Real.pi)) *
        (((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse,
          lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))).re := (rfl)

/-- The totalized transverse momentum integral vanishes for a nonintegrable Fourier slice. -/
theorem transverseIntegratedDensity_eq_zero_of_not_integrable_fourier_slice (z : ℝ)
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
    K.lightFrontFourier_transverseProfile_eq_comp_changeFrame_apply μ e ψ u e' z⁻¹]
  rw [MeasureTheory.integral_comp (e.changeFrame e')
    (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))]

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
