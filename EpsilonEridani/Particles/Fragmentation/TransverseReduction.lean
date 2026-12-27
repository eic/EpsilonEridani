/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Fourier
public import EpsilonEridani.Mathematics.Analysis.Fourier.CharFun.Inversion
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import EpsilonEridani.Relativity.LightConeBasis

/-!
# Transverse reduction of the regular quark fragmentation correlator

The abstract state-integrated profile models the projected, gauge-dressed final-state bilocal
when the field and states are supplied by the quark application. Integrating its light-front
transform over transverse momentum sets the transverse separation to zero. The supplied
field and states then give the positive collinear spectrum under the hypotheses below.
At `ω = 1/z` its frequency density is multiplied by `z`, in the quark normalization of
`FragCorrelator.collinearDensity`.

The bare reduction assumes integrability, continuity and the light-cone translation law
for the projected field on the final states. The almost-everywhere identification with the
collinear density also assumes that the unobserved momentum `r x` lies in the future causal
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
open scoped ENNReal InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

open Lorentz.Vector Parton.GTMD

/-- Orthonormal transverse coordinates for the hadron momentum and light-cone direction.
The negative Minkowski pairing on their common orthogonal complement is the Euclidean
inner product used in the transverse Fourier phase. -/
@[ext]
structure TransverseFrame {Hadron Flavor : Type*} (K : FragCorrelator Hadron Flavor) where
  /-- The coordinate equivalence onto the full Minkowski transverse plane. -/
  toLinearEquiv : Transverse ≃ₗ[ℝ] minkowskiProduct.toBilinForm.orthogonal
    (Submodule.span ℝ {K.lightConeDirection, K.momentum})
  /-- In these coordinates the Minkowski pairing is the negative Euclidean inner product. -/
  minkowskiProduct_eq (b c : Transverse) :
    ⟪(toLinearEquiv b : Lorentz.Vector), (toLinearEquiv c : Lorentz.Vector)⟫ₘ =
      -⟪b, c⟫_ℝ

variable {Hadron Flavor : Type*} {K : FragCorrelator Hadron Flavor}

attribute [simp] TransverseFrame.minkowskiProduct_eq

/-- Transverse frame vectors are orthogonal to the light-cone direction. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_lightConeDirection (e : K.TransverseFrame)
    (b : Transverse) : ⟪K.lightConeDirection, (e.toLinearEquiv b : Lorentz.Vector)⟫ₘ = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).1

/-- Transverse frame vectors are orthogonal to the hadron momentum. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_momentum (e : K.TransverseFrame)
    (b : Transverse) : ⟪K.momentum, (e.toLinearEquiv b : Lorentz.Vector)⟫ₘ = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).2

/-- Change from the coordinates of `e'` to those of `e` on the same transverse plane. -/
def TransverseFrame.changeFrame (e e' : K.TransverseFrame) : Transverse ≃ₗᵢ[ℝ] Transverse :=
  (e'.toLinearEquiv.trans e.toLinearEquiv.symm).isometryOfInner fun x y => by
    simp only [LinearEquiv.trans_apply]
    apply neg_injective
    rw [← e.minkowskiProduct_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      e'.minkowskiProduct_eq]

/-- After changing coordinates, the two frame maps represent the same four-vector. -/
@[simp]
theorem TransverseFrame.toLinearEquiv_changeFrame (e e' : K.TransverseFrame) (b : Transverse) :
    e.toLinearEquiv (e.changeFrame e' b) = e'.toLinearEquiv b := by
  simp [TransverseFrame.changeFrame]

variable (K)

/-- Choose orthonormal coordinates on the physical transverse plane. Nullness and
`P · n = 1` give a two-dimensional spacelike complement even for a null hadron momentum. -/
def transverseFrame : K.TransverseFrame := by
  let L := minkowskiLightConeBasis K.lightConeDirection K.momentum
    K.lightConeDirection_null K.lightConeDirection_normalized
  let W := L.transverse
  letI core : InnerProductSpace.Core ℝ W := minkowskiTransverseInnerProductCore L
  letI normed : NormedAddCommGroup W := core.toNormedAddCommGroup
  letI : SeminormedAddCommGroup W := normed.toSeminormedAddCommGroup
  letI : InnerProductSpace ℝ W :=
    InnerProductSpace.ofCore (𝕜 := ℝ) (F := W) inferInstance
  let b := (stdOrthonormalBasis ℝ W).reindex
    (finCongr L.finrank_transverse_minkowskiProduct_eq_two)
  let e := b.repr.symm
  refine ⟨e.toLinearEquiv.trans (LinearEquiv.ofEq _ _ (minkowskiLightConeBasis_transverse
    K.lightConeDirection K.momentum K.lightConeDirection_null
    K.lightConeDirection_normalized)), ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.coe_ofEq_apply]
  have h : (minkowskiTransverseInnerProductCore L).inner (e x) (e y) = ⟪x, y⟫_ℝ :=
    e.inner_map_map x y
  rw [minkowskiTransverseInnerProductCore_inner] at h
  exact neg_eq_iff_eq_neg.mp h

open LightFront in
-- At rest, a hadron with squared mass 2 has the ordinary two Cartesian transverse directions.
example : ∃ (L : FragCorrelator Unit Unit) (e : L.TransverseFrame),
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
  have hpair (b c : Transverse) :
      ⟪(lightFrontTransverseEquiv b : Lorentz.Vector),
        (lightFrontTransverseEquiv c : Lorentz.Vector)⟫ₘ = -⟪b, c⟫_ℝ := by
    simp only [lightFrontTransverseEquiv_apply, minkowskiProduct_ofLightFront_left,
      transversePart_ofLightFront, zero_mul, zero_add, zero_sub]
  exact ⟨L, ⟨lightFrontTransverseEquiv, hpair⟩, rfl, rfl, lightFrontTransverseEquiv_apply⟩

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : K.TransverseFrame)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- Integrate the field pairing over the supplied states at light-front separation
`s • K.lightConeDirection + e.toLinearEquiv b`. This profile represents the projected,
gauge-dressed bilocal when the application supplies the corresponding fields and states. -/
def transverseProfile (p : ℝ × Transverse) : ℂ :=
  ∫ x, ⟪ψ K 0 (u x),
    ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ ∂μ

/-- The state integral defining the transverse bilocal. -/
theorem transverseProfile_apply (s : ℝ) (b : Transverse) :
    K.transverseProfile μ e ψ u (s, b) =
      ∫ x, ⟪ψ K 0 (u x),
        ψ K (s • K.lightConeDirection + e.toLinearEquiv b) (u x)⟫_ℂ ∂μ := (rfl)

/-- The profile in `e'` is the profile in `e` after changing transverse coordinates. -/
theorem transverseProfile_eq_of_frame (e' : K.TransverseFrame) :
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
      K.lightConeProfile μ (quarkAmplitudeOfField ψ u) s := by
  simp [transverseProfile_apply, lightConeProfile_def]

/-- At a physical fraction `z`, take the real part of the transverse momentum integral
`d²k_T / (2π)²` of the light-front transform at frequency `1/z`, with the longitudinal
Fourier normalization `1/(2π)` and the quark weight `z`. Extend the result by zero. -/
def transverseIntegratedDensity (z : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun z =>
    (z / (2 * Real.pi)) *
      (((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse,
        lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))).re) z

/-- The formula for the transverse integral at a physical hadron fraction. -/
@[simp]
theorem transverseIntegratedDensity_of_mem {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    K.transverseIntegratedDensity μ e ψ u z =
      (z / (2 * Real.pi)) *
        (((2 * Real.pi) ^ 2)⁻¹ • (∫ k : Transverse,
          lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))).re :=
  indicator_of_mem hz _

/-- The transverse integral is extended by zero off the physical interval. -/
@[simp]
theorem transverseIntegratedDensity_of_notMem {z : ℝ} (hz : z ∉ Ioc (0 : ℝ) 1) :
    K.transverseIntegratedDensity μ e ψ u z = 0 :=
  indicator_of_notMem hz _

/-- The transverse momentum integral is independent of the orthonormal frame. -/
theorem transverseIntegratedDensity_eq_of_frame (e' : K.TransverseFrame) (z : ℝ) :
    K.transverseIntegratedDensity μ e ψ u z = K.transverseIntegratedDensity μ e' ψ u z := by
  by_cases hz : z ∈ Ioc (0 : ℝ) 1
  · rw [K.transverseIntegratedDensity_of_mem μ e ψ u hz,
      K.transverseIntegratedDensity_of_mem μ e' ψ u hz,
      K.transverseProfile_eq_of_frame μ e ψ u e']
    simp_rw [← lightFrontFourier_comp_linearIsometry]
    rw [(e.changeFrame e').measurePreserving.integral_comp
      (e.changeFrame e').toHomeomorph.measurableEmbedding
      (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))]
  · simp [hz]

variable (r : X → Lorentz.Vector) (hr : Measurable fun x => K.frequency (r x))
  (hA : AEMeasurable (K.stateWeight (quarkAmplitudeOfField ψ u)) μ)

include hr hA in
/-- The light-cone restriction of the transverse bilocal is the characteristic function
of the final-state spectrum at the opposite separation. -/
private theorem transverseProfile_zero_eq_charFun (s : ℝ)
    (hphase : ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x)) :
    K.transverseProfile μ e ψ u (s, 0) =
      charFun (K.spectralMeasure μ r (quarkAmplitudeOfField ψ u)) (-s) := by
  rw [K.transverseProfile_zero]
  apply K.lightConeProfile_eq_charFun μ r _ hr hA
  simpa using hphase

variable (hphase : ∀ s : ℝ, ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
  Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x))

include hr hA hphase in
/-- Transverse integration gives `z` times the continuous Fourier inversion density of the
positive collinear spectrum. The phase hypothesis is the light-cone translation law of the
projected field on the final states. -/
theorem transverseIntegratedDensity_eq_mul_charFunDensity {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u z =
      z * (K.spectralMeasure μ r (quarkAmplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  rw [K.transverseIntegratedDensity_of_mem μ e ψ u hz,
    inv_two_pi_sq_smul_integral_lightFrontFourier _ hφ _ hF hc]
  simp_rw [fun s => K.transverseProfile_zero_eq_charFun μ e ψ u r hr hA s (hphase s),
    Measure.charFunDensity_def, div_eq_mul_inv, mul_assoc]
  congr 2
  rw [← integral_neg_eq_self]
  congr with s
  simp only [neg_neg, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
  ring_nf

include hr hA hphase in
/-- Under the light-cone translation law and transverse inversion hypotheses, the density is
pointwise nonnegative. Off the physical interval it is zero. -/
theorem transverseIntegratedDensity_nonneg (z : ℝ)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hreg : z ∈ Ioc (0 : ℝ) 1 →
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) ∧
      ContinuousAt (fun b : Transverse => ∫ s : ℝ,
        Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    0 ≤ K.transverseIntegratedDensity μ e ψ u z := by
  by_cases hz : z ∈ Ioc (0 : ℝ) 1
  · obtain ⟨hF, hc⟩ := hreg hz
    rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hA hphase hz hφ hF hc]
    exact mul_nonneg hz.1.le (Measure.charFunDensity_nonneg _)
  · simp [hz]

include hr hA hphase in
/-- The transverse momentum integral and the collinear density agree almost everywhere on
`(0, 1]` under the light-cone translation law and the causal spectrum condition `0 ≤ r x`
almost everywhere on the final states. The integrability and continuity hypotheses allow
Fourier inversion to recover the Lebesgue density of the final-state spectrum. -/
theorem transverseIntegratedDensity_ae_eq_collinearDensity
    (hX : ∀ᵐ x ∂μ, Lorentz.Vector.causallyFollows 0 (r x))
    [IsFiniteMeasure (K.spectralMeasure μ r (quarkAmplitudeOfField ψ u))]
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hreg : ∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 1),
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) ∧
      ContinuousAt (fun b : Transverse => ∫ s : ℝ,
        Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      K.collinearDensity μ r (quarkAmplitudeOfField ψ u) := by
  let ν := K.spectralMeasure μ r (quarkAmplitudeOfField ψ u)
  have hchar : Integrable (charFun ν) :=
    ((Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg).mp
      (hline.congr (ae_of_all _ fun s =>
        K.transverseProfile_zero_eq_charFun μ e ψ u r hr hA s (hphase s)))
  have hdens := Measure.eq_withDensity_charFunDensity hchar
  have hac : ν ≪ volume := hdens ▸ withDensity_absolutelyContinuous _ _
  have hrnInv := ae_of_ae_map measurable_inv.aemeasurable
    ((map_inv_absolutelyContinuous Measure.AbsolutelyContinuous.rfl).ae_le
      (ae_rnDeriv_eq_charFunDensity hchar))
  have hD := K.collinearDensity_ae_eq_mul μ r (quarkAmplitudeOfField ψ u)
    (K.ae_one_le_spectralMeasure μ r (quarkAmplitudeOfField ψ u) hr hX) hac
  filter_upwards [hD, ae_restrict_of_ae hrnInv, hreg, ae_restrict_mem measurableSet_Ioc]
    with z hDz hrnz hzreg hz
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hA hphase hz hφ
    hzreg.1 hzreg.2, hDz, hrnz, ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg _)]

/-- A family of correlators satisfying light-cone translation and pointwise transverse Fourier
inversion on `(0, 1]` gives a fragmentation density with physical support and nonnegativity. -/
theorem assumptions_transverseIntegratedDensity {Hadr Flav : Type}
    (C : Hadr → Flav → ℝ → FragCorrelator Hadr Flav)
    (m : Hadr → Flav → ℝ → Measure X)
    (p : Hadr → Flav → ℝ → X → Lorentz.Vector)
    (frame : ∀ h i Q, (C h i Q).TransverseFrame)
    (field : FragCorrelator Hadr Flav → Lorentz.Vector → H →ₗ[ℂ] E) (states : X → H)
    (hfreq : ∀ h i Q, Measurable fun x => (C h i Q).frequency (p h i Q x))
    (hweight : ∀ h i Q,
      AEMeasurable ((C h i Q).stateWeight (quarkAmplitudeOfField field states)) (m h i Q))
    (htranslation : ∀ h i Q (s : ℝ), ∀ᵐ x ∂m h i Q,
      field (C h i Q) (s • (C h i Q).lightConeDirection) (states x) =
        Complex.exp (↑(-s * (C h i Q).frequency (p h i Q x)) * Complex.I) •
          field (C h i Q) 0 (states x))
    (hprofile : ∀ h i Q,
      Integrable ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field states))
    (hinversion : ∀ h i Q z, z ∈ Ioc (0 : ℝ) 1 →
      (Integrable fun k => lightFrontFourier z⁻¹ k
        ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field states)) ∧
      ContinuousAt (fun b : Transverse => ∫ s : ℝ,
        Complex.exp (↑(z⁻¹ * s) * Complex.I) *
          (C h i Q).transverseProfile (m h i Q) (frame h i Q) field states (s, b)) 0) :
    Assumptions (fun h i z Q =>
      (C h i Q).transverseIntegratedDensity (m h i Q) (frame h i Q) field states z) where
  support h i z Q hz := (C h i Q).transverseIntegratedDensity_of_notMem _ _ _ _ (by grind)
  nonneg h i z Q _ _ := (C h i Q).transverseIntegratedDensity_nonneg _ _ _ _
    (p h i Q) (hfreq h i Q) (hweight h i Q) (htranslation h i Q) z
    (hprofile h i Q) (hinversion h i Q z)

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
