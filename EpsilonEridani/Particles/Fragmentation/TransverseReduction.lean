/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear.Fourier
public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Inversion
public import EpsilonEridani.Relativity.TransverseFrame
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bare transverse reduction of the quark fragmentation correlator

The abstract state-integrated profile models the projected, gauge-dressed final-state bilocal
when the field and states are supplied by the quark application. Integrating its light-front
transform over transverse momentum sets the transverse separation to zero. The supplied
field and states then give the positive collinear spectrum under the hypotheses below.
At `ω = 1/z` its frequency density is multiplied by `z`, in the quark normalization of
`FragCorrelator.collinearDensity`.

The state pairing must be integrable at almost every separation to interpret the profile as
an absolutely convergent final-state sum. The integrable squared origin amplitude,
almost-everywhere measurable spectral frequency and almost-everywhere light-cone translation
law give absolute convergence of that sum at almost every zero-transverse separation by
`FragCorrelator.integrable_lightConeProfile_integrand`.
Transverse Fourier inversion uses integrability of the full profile and the stated transverse
Fourier regularity.
Integrability of the zero-transverse slice ensures absolute convergence of the longitudinal
spectral inversion used to identify the collinear density almost everywhere on `(0, 1]`.
Pointwise physical support uses the future-causal condition on `r x` and transverse inversion
at the fraction being tested outside `[0, 1]` whenever its Fourier slice is integrable.
The totalized density vanishes when the full profile or the Fourier slice is nonintegrable.
The transverse momentum is conjugate to the transverse separation of the quark fields.
As discussed after equations (41)–(43) of the reference below, rapidity regularization
before transverse integration changes the relation, and the formal transverse integrals
can have ultraviolet divergences. Matching a subtracted, renormalized TMD to the
collinear density requires additional input.

See *Parton fragmentation functions*, arXiv:1607.02521,
equations (8), (11), (13), (16) and (41). The identification of the longitudinal Fourier
integral with a spectral density uses TauCeti's `Measure.eq_withDensity_charFunDensity`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

open Lorentz.Vector

local notation "Transverse" => EuclideanSpace ℝ (Fin 2)

/-- Choose orthonormal coordinates on the physical transverse plane using the normalized
light-cone direction and the hadron momentum. -/
def transverseFrame {Hadron Flavor : Type*} (K : FragCorrelator Hadron Flavor) :
    TransverseFrame K.lightConeDirection K.momentum := by
  refine TransverseFrame.ofNull _ _ K.lightConeDirection_null ?_
  rw [minkowskiProduct_symm, K.lightConeDirection_normalized]
  exact one_ne_zero

open LightFront in
-- At rest, a hadron with squared mass 2 has the ordinary two Cartesian transverse directions.
example : ∃ (L : FragCorrelator Unit Unit)
    (e : TransverseFrame L.lightConeDirection L.momentum),
    L.momentum = ofLightFront 1 1 0 ∧ L.lightConeDirection = ofLightFront 0 1 0 ∧
      ∀ b : Transverse, (e.toLinearEquiv b : Lorentz.Vector) = ofLightFront 0 0 b := by
  have htime (a b : ℝ) : (ofLightFront a b 0).timeComponent = (a + b) / √2 :=
    ofLightFront_inl a b 0 0
  let L : FragCorrelator Unit Unit :=
    { hadron := (), flavor := (), scaleSq := 1
      momentum := ofLightFront 1 1 0
      lightConeDirection := ofLightFront 0 1 0
      linkPath := .stapleFuture
      momentum_future := causallyFollows_zero_iff.mpr
        ⟨by norm_num [minkowskiProduct_ofLightFront_self], by
          rw [htime]
          positivity⟩
      lightConeDirection_future := causallyFollows_zero_iff.mpr
        ⟨by norm_num only [minkowskiProduct_ofLightFront_self, norm_zero], by
          rw [htime]
          positivity⟩
      lightConeDirection_null := by
        norm_num only [minkowskiProduct_ofLightFront_self, norm_zero]
      lightConeDirection_normalized := by
        norm_num only [minkowskiProduct_ofLightFront_left, plusComponent_ofLightFront,
          minusComponent_ofLightFront, transversePart_ofLightFront, inner_zero_left] }
  refine ⟨L, TransverseFrame.ofLightFront one_ne_zero 1, rfl, rfl, ?_⟩
  intro b
  simpa only [TransverseFrame.ofLightFront_toLinearEquiv] using
    lightFrontTransverseEquiv_apply (a := 1) one_ne_zero 1 b

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : TransverseFrame K.lightConeDirection K.momentum)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- Integrate the field pairing over the supplied states at light-front separation
`s • K.lightConeDirection + e.toLinearEquiv b`. This profile represents the projected,
gauge-dressed bilocal when the application supplies the corresponding fields and states.
The state integral represents the final-state sum at separations where the pairing is integrable. -/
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
  funext p
  rcases p with ⟨s, b⟩
  simp only [transverseProfile_apply, TransverseFrame.toLinearEquiv_changeFrame]

/-- The full profile is integrable in either frame under the same hypothesis. -/
theorem integrable_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) :
    Integrable (K.transverseProfile μ e' ψ u) ↔ Integrable (K.transverseProfile μ e ψ u) := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', Measure.volume_eq_prod]
  exact (e.changeFrame e').integrable_comp_prodMap_id_iff volume

/-- The momentum profile in `e'` is the profile in `e` at the corresponding transverse
momentum. -/
theorem lightFrontFourier_transverseProfile_eq_comp_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) (k : Transverse) :
    lightFrontFourier ω k (K.transverseProfile μ e' ψ u) =
      lightFrontFourier ω (e.changeFrame e' k) (K.transverseProfile μ e ψ u) := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontFourier_comp_linearIsometry]

/-- Integrability of a transverse Fourier slice is independent of the frame. -/
theorem integrable_lightFrontFourier_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    (Integrable fun k => lightFrontFourier ω k (K.transverseProfile μ e' ψ u)) ↔
      (Integrable fun k => lightFrontFourier ω k (K.transverseProfile μ e ψ u)) := by
  simp_rw [K.lightFrontFourier_transverseProfile_eq_comp_changeFrame μ e ψ u e' ω]
  exact MeasureTheory.integrable_comp (e.changeFrame e')
    (fun k => lightFrontFourier ω k (K.transverseProfile μ e ψ u))

/-- Continuity of the longitudinal Fourier integral at zero transverse separation is independent
of the frame. -/
theorem continuousAt_lightFrontLongitudinalFourier_transverseProfile_iff_changeFrame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (ω : ℝ) :
    ContinuousAt (lightFrontLongitudinalFourier ω (K.transverseProfile μ e' ψ u)) 0 ↔
      ContinuousAt (lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u)) 0 := by
  rw [K.transverseProfile_eq_comp_changeFrame μ e ψ u e', lightFrontLongitudinalFourier_comp]
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, map_zero] using
    (e.changeFrame e').toHomeomorph.isOpenQuotientMap.continuousAt_comp_iff
      (g := lightFrontLongitudinalFourier ω (K.transverseProfile μ e ψ u))
      (x := (0 : Transverse))

/-- At zero transverse separation the bilocal is the light-cone state integral of the same
field and final states. -/
@[simp]
theorem transverseProfile_zero (s : ℝ) :
    K.transverseProfile μ e ψ u (s, 0) =
      K.lightConeProfile μ (amplitudeOfField ψ u) s := by
  simp [transverseProfile_apply, lightConeProfile_def]

/-- At fraction `z`, take the real part of the transverse momentum integral
`d²k_T / (2π)²` of the light-front transform at frequency `1/z`, with the longitudinal
Fourier normalization `1/(2π)` and the quark weight `z`. The totalized Bochner integral
returns zero when the transverse transform at that frequency is nonintegrable. -/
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
/-- At zero transverse separation the profile agrees almost everywhere with the reflected
characteristic function of the spectral measure, under the almost-everywhere light-cone phase
law and almost-everywhere measurability of the frequency and state weights. -/
theorem transverseProfile_zero_ae_eq_charFun
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) :
    (fun s : ℝ => K.transverseProfile μ e ψ u (s, 0)) =ᵐ[volume]
      fun s => charFun (K.spectralMeasure μ r (amplitudeOfField ψ u)) (-s) := by
  filter_upwards [hphase] with s hs
  rw [K.transverseProfile_zero]
  apply K.lightConeProfile_eq_charFun μ r _ hr hA
  simpa only [amplitudeOfField_apply, zero_smul] using hs

include hr hphase in
/-- The bare transverse momentum integral gives `z` times the totalized inversion function
`charFunDensity` of the positive collinear spectrum. This uses the almost-everywhere light-cone
phase law and almost-everywhere measurability of spectral frequency and state weights. It also
requires an integrable profile, an integrable transverse Fourier slice at frequency `z⁻¹`, and
continuity of the longitudinal transform at zero transverse separation. When the spectrum is
finite and its characteristic function is integrable, the inversion function is its Lebesgue
density by `Measure.eq_withDensity_charFunDensity`. -/
theorem transverseIntegratedDensity_eq_mul_charFunDensity
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) (z : ℝ)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z =
      z * (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    integral_lightFrontFourier z⁻¹ hφ hF hc, finrank_euclideanSpace_fin,
    ← Complex.ofReal_pow, ← Complex.real_smul, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]
  have hline := K.transverseProfile_zero_ae_eq_charFun μ e ψ u r hr hphase hA
  rw [lightFrontLongitudinalFourier_def, Real.fourier_congr_ae hline]
  have hchar := charFunDensity_eq_integral_charFun_neg
    (K.spectralMeasure μ r (amplitudeOfField ψ u)) z⁻¹
  rw [Real.fourier_neg_div_two_pi]
  simp only [smul_eq_mul, hchar, div_eq_mul_inv, mul_assoc]

include hr hphase in
private theorem transverseIntegratedDensity_eq_zero_or_eq_mul_charFunDensity
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) (z : ℝ)
    (hc : Integrable (K.transverseProfile μ e ψ u) →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) →
      ContinuousAt (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z = 0 ∨
      K.transverseIntegratedDensity μ e ψ u z =
        z * (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  by_cases hφ : Integrable (K.transverseProfile μ e ψ u)
  · by_cases hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)
    · exact Or.inr (K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hphase
        hA z hφ hF (hc hφ hF))
    · exact Or.inl (K.transverseIntegratedDensity_eq_zero_of_not_integrable_slice μ e ψ u z hF)
  · exact Or.inl (K.transverseIntegratedDensity_eq_zero_of_not_integrable μ e ψ u z hφ)

include hr hphase in
/-- The density is nonnegative at nonnegative fractions by the light-cone translation law
and transverse inversion when the profile and Fourier slice are integrable. The spectral
frequency and state weights must be almost everywhere measurable. -/
theorem transverseIntegratedDensity_nonneg
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ) {z : ℝ} (hz : 0 ≤ z)
    (hc : Integrable (K.transverseProfile μ e ψ u) →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) →
      ContinuousAt (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    0 ≤ K.transverseIntegratedDensity μ e ψ u z := by
  rcases K.transverseIntegratedDensity_eq_zero_or_eq_mul_charFunDensity μ e ψ u r hr hphase
      hA z hc with hzero | hdensity
  · rw [hzero]
  · rw [hdensity]
    exact mul_nonneg hz (Measure.charFunDensity_nonneg _)

include hr hphase in
/-- The density vanishes off `[0, 1]`. For integrable profiles and Fourier slices, this follows
from the causal spectrum by the light-cone translation law and pointwise transverse inversion.
The spectral frequency and state weights must be almost everywhere measurable. -/
theorem transverseIntegratedDensity_eq_zero_of_notMem_Icc
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ u)) μ)
    (hX : ∀ᵐ x ∂μ, Lorentz.Vector.causallyFollows 0 (r x))
    {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1)
    (hc : Integrable (K.transverseProfile μ e ψ u) →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) →
      ContinuousAt (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
    K.transverseIntegratedDensity μ e ψ u z = 0 := by
  rcases K.transverseIntegratedDensity_eq_zero_or_eq_mul_charFunDensity μ e ψ u r hr hphase
      hA z hc with hzero | hdensity
  · exact hzero
  simp only [mem_Icc, not_and_or, not_le] at hz
  have hinv : z⁻¹ < 1 :=
    inv_lt_one_iff₀.mpr (hz.imp le_of_lt id)
  have hnull : K.spectralMeasure μ r (amplitudeOfField ψ u) (Iio (1 : ℝ)) = 0 := by
    simpa only [ae_iff, not_le, Iio_def] using
      K.ae_one_le_spectralMeasure μ r (amplitudeOfField ψ u) hr hX
  have hzero : (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ = 0 := by
    by_contra hne
    exact Measure.subset_compl_support_of_isOpen isOpen_Iio hnull hinv
      (support_charFunDensity_subset hne)
  rw [hdensity, hzero, mul_zero]

include hr hstate hphase in
/-- The transverse momentum integral and the collinear density agree almost everywhere on
`(0, 1]` under the light-cone translation law and almost-everywhere measurability of the spectral
frequency. The squared origin amplitude and the full profile
are integrable. Integrability of the zero-transverse slice gives absolute convergence of the
longitudinal spectral inversion. For almost every `z ∈ (0, 1]`, the
light-front transform at frequency `z⁻¹` is integrable and the longitudinal Fourier integral
is continuous at zero transverse separation. -/
theorem transverseIntegratedDensity_ae_eq_collinearDensity
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hreg : ∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 1),
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) ∧
      ContinuousAt (lightFrontLongitudinalFourier z⁻¹ (K.transverseProfile μ e ψ u)) 0) :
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

/-- Almost-everywhere measurable frequency and state weights, light-cone translation, a causal
spectrum, and transverse inversion for integrable profiles and slices at nonzero fractions give
a fragmentation density with physical support and nonnegativity. -/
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
    (hcausal : ∀ h i Q, ∀ᵐ x ∂m h i Q, Lorentz.Vector.causallyFollows 0 (p h i Q x))
    (htranslation : ∀ h i Q, ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂m h i Q,
      field (C h i Q) (s • (C h i Q).lightConeDirection) (states h i Q x) =
        Complex.exp (↑(-s * (C h i Q).frequency (p h i Q x)) * Complex.I) •
          field (C h i Q) 0 (states h i Q x))
    (hinversion : ∀ h i Q (z : ℝ), z ≠ 0 →
      Integrable ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q)) →
      (Integrable fun k => lightFrontFourier z⁻¹ k
        ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q))) →
      ContinuousAt (lightFrontLongitudinalFourier z⁻¹
        ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q))) 0) :
    Assumptions (fun h i z Q =>
      (C h i Q).transverseIntegratedDensity (m h i Q) (frame h i Q) field (states h i Q) z) where
  support h i z Q hz := by
    exact (C h i Q).transverseIntegratedDensity_eq_zero_of_notMem_Icc _ _ _ _
      (p h i Q) (hfreq h i Q) (htranslation h i Q) (hstate h i Q) (hcausal h i Q)
      (by grind) (hinversion h i Q z (by grind))
  nonneg h i z Q hz _ := by
    by_cases hz0 : z = 0
    · simp [hz0]
    exact (C h i Q).transverseIntegratedDensity_nonneg _ _ _ _
      (p h i Q) (hfreq h i Q) (htranslation h i Q) (hstate h i Q)
      hz (hinversion h i Q z hz0)

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
