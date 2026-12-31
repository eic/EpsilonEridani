/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Fourier
public import EpsilonEridani.Relativity.LightConeBasis
import EpsilonEridani.Mathematics.Analysis.Bochner.CharFun.Inversion
import Mathlib.MeasureTheory.Group.Integral

/-!
# Bare transverse reduction of the quark fragmentation correlator

The abstract state-integrated profile models the projected, gauge-dressed final-state bilocal
when the field and states are supplied by the quark application. Integrating its light-front
transform over transverse momentum sets the transverse separation to zero. The supplied
field and states then give the positive collinear spectrum under the hypotheses below.
At `ω = 1/z` its frequency density is multiplied by `z`, in the quark normalization of
`FragCorrelator.collinearDensity`.

The pointwise Fourier identity assumes integrability of the state pairing at almost every
separation and of the squared origin amplitude over the final states. The light-cone
translation law then ensures convergence of the state integral at every zero-transverse
separation. Fourier inversion also requires integrability of the full profile and its
restriction to the line of zero transverse separation, together with the stated transverse
Fourier regularity. The support theorem and the almost-everywhere identification with the
collinear density also assume that the unobserved momentum `r x` lies in the future causal
cone (`0 ≤ r x` in the causal order) almost everywhere.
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
open scoped InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

open Lorentz.Vector Parton.GTMD

/-- Choose orthonormal coordinates on the physical transverse plane using the normalized
light-cone direction and the hadron momentum. -/
def transverseFrame {Hadron Flavor : Type*} (K : FragCorrelator Hadron Flavor) :
    TransverseFrame K.lightConeDirection K.momentum := by
  refine TransverseFrame.ofNull _ _ K.lightConeDirection_null ?_
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (isSymm_toBilinForm_minkowskiProduct.eq _ _).trans K.lightConeDirection_normalized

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
  let e := lightFrontTransverseEquiv (a := 1) one_ne_zero 1
  have hpair (b c : Transverse) :
      ⟪(e b : Lorentz.Vector), (e c : Lorentz.Vector)⟫ₘ = -⟪b, c⟫_ℝ := by
    simp only [e, lightFrontTransverseEquiv_apply, minkowskiProduct_ofLightFront_left,
      transversePart_ofLightFront, zero_mul, zero_add, zero_sub]
  exact ⟨L, ⟨e, hpair⟩, rfl, rfl, lightFrontTransverseEquiv_apply one_ne_zero 1⟩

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

/-- At zero transverse separation the bilocal is the light-cone state integral of the same
field and final states. -/
@[simp]
theorem transverseProfile_zero (s : ℝ) :
    K.transverseProfile μ e ψ u (s, 0) =
      K.lightConeProfile μ (amplitudeOfField ψ u) s := by
  simp [transverseProfile_apply, lightConeProfile_def]

/-- At fraction `z`, take the real part of the transverse momentum integral
`d²k_T / (2π)²` of the light-front transform at frequency `1/z`, with the longitudinal
Fourier normalization `1/(2π)` and the quark weight `z`. -/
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

/-- The quark weight makes the transverse density vanish at zero fraction. -/
@[simp]
theorem transverseIntegratedDensity_zero : K.transverseIntegratedDensity μ e ψ u 0 = 0 := by
  simp [transverseIntegratedDensity_def]

/-- The transverse momentum integral is independent of the orthonormal frame. -/
theorem transverseIntegratedDensity_eq_of_frame
    (e' : TransverseFrame K.lightConeDirection K.momentum) (z : ℝ) :
    K.transverseIntegratedDensity μ e ψ u z = K.transverseIntegratedDensity μ e' ψ u z := by
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    K.transverseIntegratedDensity_def μ e' ψ u z,
    K.transverseProfile_eq_comp_changeFrame μ e ψ u e']
  simp_rw [← lightFrontFourier_comp_linearIsometry]
  rw [(e.changeFrame e').measurePreserving.integral_comp
    (e.changeFrame e').toHomeomorph.measurableEmbedding
    (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))]

variable (r : X → Lorentz.Vector) (hr : Measurable fun x => K.frequency (r x))
  (hstate : Integrable (fun x => (K.stateWeight (amplitudeOfField ψ u) x : ℝ)) μ)

include hr hstate in
/-- On the light-cone slice the state integral converges absolutely and gives the
characteristic function of the final-state spectrum at the opposite separation. -/
private theorem transverseProfile_zero_integrable_and_eq_charFun (s : ℝ)
    (hphase : ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x)) :
    Integrable (fun x => ⟪ψ K 0 (u x), ψ K (s • K.lightConeDirection) (u x)⟫_ℂ) μ ∧
    K.transverseProfile μ e ψ u (s, 0) =
      charFun (K.spectralMeasure μ r (amplitudeOfField ψ u)) (-s) := by
  have hA := aemeasurable_coe_nnreal_real_iff.mp hstate.aemeasurable
  constructor
  · simpa only [amplitudeOfField_apply, zero_smul] using
      K.integrable_lightConeProfile_integrand μ r (amplitudeOfField ψ u) hr
        (by simpa only [coe_stateWeight] using hstate) s
        (by simpa only [amplitudeOfField_apply, zero_smul] using hphase)
  · rw [K.transverseProfile_zero]
    apply K.lightConeProfile_eq_charFun μ r _ hr hA
    simpa using hphase

variable (hphase : ∀ s : ℝ, ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
  Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x))
  (_hpair : ∀ᵐ p : ℝ × Transverse ∂volume,
    Integrable (fun x => ⟪ψ K 0 (u x),
      ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ) μ)

include hr hstate hphase in
/-- The bare transverse momentum integral gives `z` times the continuous inversion density of the
positive collinear spectrum. The state pairing is integrable at almost every separation, and
the integrable squared origin amplitude and the light-cone translation law give absolute
convergence of the state integral at every separation on the zero-transverse slice. The full
profile, its restriction to that slice, and its light-front transform at frequency `z⁻¹` are
integrable. Its longitudinal Fourier integral is continuous at zero transverse separation.
The two convergence hypotheses on the state pairing and the slice ensure that the state sum
and spectral inversion represent absolutely convergent integrals. -/
theorem transverseIntegratedDensity_eq_mul_charFunDensity
    (_hpair : ∀ᵐ p : ℝ × Transverse ∂volume,
      Integrable (fun x => ⟪ψ K 0 (u x),
        ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ) μ)
    (z : ℝ)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (_hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u z =
      z * (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    integral_lightFrontFourier z⁻¹ hφ hF hc, ← Complex.ofReal_pow, ← Complex.real_smul,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  simp_rw [fun s =>
    (K.transverseProfile_zero_integrable_and_eq_charFun μ e ψ u r hr hstate s (hphase s)).2]
  -- Reflect the inversion integral to match the phase of the light-front transform.
  rw [Measure.charFunDensity_def, ← integral_neg_eq_self
    (fun s : ℝ => Complex.exp (↑(z⁻¹ * s) * Complex.I) *
      charFun (K.spectralMeasure μ r (amplitudeOfField ψ u)) (-s)) volume]
  simp only [neg_neg, Complex.ofReal_mul, Complex.ofReal_neg, mul_neg, neg_mul,
    mul_comm ((z⁻¹ : ℝ) : ℂ), div_eq_mul_inv, mul_assoc]

include hr hstate hphase _hpair in
/-- Under the light-cone translation law and Fourier inversion hypotheses, including
integrability on the zero-transverse slice, the density is nonnegative at nonnegative fractions. -/
theorem transverseIntegratedDensity_nonneg {z : ℝ} (hz : 0 ≤ z)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    0 ≤ K.transverseIntegratedDensity μ e ψ u z := by
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hstate hphase _hpair
    z hφ hline hF hc]
  exact mul_nonneg hz (Measure.charFunDensity_nonneg _)

include hr hstate hphase _hpair in
/-- Under the light-cone translation law and Fourier inversion hypotheses, including integrability
on the zero-transverse slice, the causal spectrum forces the transverse momentum integral to
vanish off `[0, 1]`. -/
theorem transverseIntegratedDensity_eq_zero_of_notMem_Icc
    (hX : ∀ᵐ x ∂μ, Lorentz.Vector.causallyFollows 0 (r x))
    {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u z = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hz
  have hinv : z⁻¹ < 1 :=
    hz.elim (fun h => (inv_neg_iff.mpr h).trans zero_lt_one) inv_lt_one_of_one_lt₀
  have hnull : K.spectralMeasure μ r (amplitudeOfField ψ u) (Iio (1 : ℝ)) = 0 := by
    simpa only [ae_iff, not_le, Iio_def] using
      K.ae_one_le_spectralMeasure μ r (amplitudeOfField ψ u) hr hX
  have hzero : (K.spectralMeasure μ r (amplitudeOfField ψ u)).charFunDensity z⁻¹ = 0 := by
    by_contra hne
    exact Measure.subset_compl_support_of_isOpen isOpen_Iio hnull hinv
      (support_charFunDensity_subset hne)
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hstate hphase _hpair
    z hφ hline hF hc, hzero, mul_zero]

include hr hstate hphase _hpair in
/-- The transverse momentum integral and the collinear density agree almost everywhere on
`(0, 1]` under the light-cone translation law and the causal spectrum condition `0 ≤ r x`
almost everywhere on the final states. The state pairing is integrable at almost every separation.
The squared origin amplitude, the full profile, and its restriction to zero transverse
separation are integrable. For almost every `z ∈ (0, 1]`, the
light-front transform at frequency `z⁻¹` is integrable and the longitudinal Fourier integral
is continuous at zero transverse separation. -/
theorem transverseIntegratedDensity_ae_eq_collinearDensity
    (hX : ∀ᵐ x ∂μ, Lorentz.Vector.causallyFollows 0 (r x))
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hreg : ∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 1),
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) ∧
      ContinuousAt (fun b : Transverse => ∫ s : ℝ,
        Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      K.collinearDensity μ r (amplitudeOfField ψ u) := by
  let ν := K.spectralMeasure μ r (amplitudeOfField ψ u)
  have : IsFiniteMeasure ν :=
    (K.isFiniteMeasure_spectralMeasure_iff μ r _ hr).mpr <|
      hasFiniteIntegral_iff_ofNNReal.mp hstate.hasFiniteIntegral
  have hchar : Integrable (charFun ν) :=
    hline.comp_neg.congr (ae_of_all _ fun s => by
      simpa only [neg_neg] using
        (K.transverseProfile_zero_integrable_and_eq_charFun μ e ψ u r hr hstate
          (-s) (hphase (-s))).2)
  have hD := K.collinearDensity_ae_eq_mul_charFunDensity μ r (amplitudeOfField ψ u)
    (K.ae_one_le_spectralMeasure μ r (amplitudeOfField ψ u) hr hX) hchar
  filter_upwards [hD, hreg] with z hDz hzreg
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hstate hphase _hpair z hφ
    hline hzreg.1 hzreg.2, hDz]

/-- Integrable squared origin amplitudes and state pairings at almost every separation,
light-cone translation, a causal spectrum, integrable profiles and zero-transverse slices,
and pointwise transverse Fourier inversion at nonzero fractions give a fragmentation density
with physical support and nonnegativity. -/
theorem assumptions_transverseIntegratedDensity {Hadr Flav : Type}
    (C : Hadr → Flav → ℝ → FragCorrelator Hadr Flav)
    (m : Hadr → Flav → ℝ → Measure X)
    (p : Hadr → Flav → ℝ → X → Lorentz.Vector)
    (frame : ∀ h i Q, TransverseFrame (C h i Q).lightConeDirection (C h i Q).momentum)
    (field : FragCorrelator Hadr Flav → Lorentz.Vector → H →ₗ[ℂ] E)
    (states : Hadr → Flav → ℝ → X → H)
    (hfreq : ∀ h i Q, Measurable fun x => (C h i Q).frequency (p h i Q x))
    (hstate : ∀ h i Q, Integrable
      (fun x => ((C h i Q).stateWeight (amplitudeOfField field (states h i Q)) x : ℝ)) (m h i Q))
    (hcausal : ∀ h i Q, ∀ᵐ x ∂m h i Q, Lorentz.Vector.causallyFollows 0 (p h i Q x))
    (htranslation : ∀ h i Q (s : ℝ), ∀ᵐ x ∂m h i Q,
      field (C h i Q) (s • (C h i Q).lightConeDirection) (states h i Q x) =
        Complex.exp (↑(-s * (C h i Q).frequency (p h i Q x)) * Complex.I) •
          field (C h i Q) 0 (states h i Q x))
    (hpair : ∀ h i Q, ∀ᵐ y : ℝ × Transverse ∂volume,
      Integrable (fun x => ⟪field (C h i Q) 0 (states h i Q x),
        field (C h i Q) (y.1 • (C h i Q).lightConeDirection + (frame h i Q).toLinearEquiv y.2)
          (states h i Q x)⟫_ℂ) (m h i Q))
    (hprofile : ∀ h i Q,
      Integrable ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q)))
    (hline : ∀ h i Q, Integrable fun s : ℝ =>
      (C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q) (s, 0))
    (hinversion : ∀ h i Q (z : ℝ), z ≠ 0 →
      (Integrable fun k => lightFrontFourier z⁻¹ k
        ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q))) ∧
      ContinuousAt (fun b : Transverse => ∫ s : ℝ,
        Complex.exp (↑(z⁻¹ * s) * Complex.I) *
          (C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q) (s, b)) 0) :
    Assumptions (fun h i z Q =>
      (C h i Q).transverseIntegratedDensity (m h i Q) (frame h i Q) field (states h i Q) z) where
  support h i z Q hz := by
    obtain ⟨hF, hc⟩ := hinversion h i Q z (by grind)
    exact (C h i Q).transverseIntegratedDensity_eq_zero_of_notMem_Icc _ _ _ _
      (p h i Q) (hfreq h i Q) (hstate h i Q) (htranslation h i Q) (hpair h i Q) (hcausal h i Q)
      (by grind) (hprofile h i Q) (hline h i Q) hF hc
  nonneg h i z Q hz _ := by
    by_cases hz0 : z = 0
    · simp [hz0]
    obtain ⟨hF, hc⟩ := hinversion h i Q z hz0
    exact (C h i Q).transverseIntegratedDensity_nonneg _ _ _ _
      (p h i Q) (hfreq h i Q) (hstate h i Q) (htranslation h i Q) (hpair h i Q)
      hz (hprofile h i Q) (hline h i Q) hF hc

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
