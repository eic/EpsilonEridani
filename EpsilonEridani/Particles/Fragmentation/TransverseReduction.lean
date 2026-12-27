/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Fourier
public import EpsilonEridani.Mathematics.Analysis.Bochner.CharFun.Inversion
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import EpsilonEridani.Relativity.LightConeBasis
import TauCeti.Analysis.InnerProductSpace.Positive.Definite

/-!
# Bare transverse reduction of the quark fragmentation correlator

The abstract state-integrated profile models the projected, gauge-dressed final-state bilocal
when the field and states are supplied by the quark application. Integrating its light-front
transform over transverse momentum sets the transverse separation to zero. The supplied
field and states then give the positive collinear spectrum under the hypotheses below.
At `ω = 1/z` its frequency density is multiplied by `z`, in the quark normalization of
`FragCorrelator.collinearDensity`.

The bare Fourier identity assumes integrability of the field pairing over the final states at
every separation, integrability of the resulting profile, and the stated Fourier regularity and
light-cone translation law. The support theorem and the almost-everywhere
identification with the collinear density also assume that the unobserved momentum `r x` lies
in the future causal cone (`0 ≤ r x` in the causal order) almost everywhere. Integrability of
the pairing at the origin gives finiteness of the spectral measure.
The transverse momentum is conjugate to the transverse separation of the quark fields.
As discussed after equations (41)–(43) of the reference below, rapidity regularization
before transverse integration changes the relation, and the formal transverse integrals
can have ultraviolet divergences. Matching a subtracted, renormalized TMD to the
collinear density requires additional input.

See *Parton fragmentation functions*, arXiv:1607.02521,
equations (8), (11), (13), (16) and (41). The identification of the longitudinal Fourier
integral with a spectral density uses TauCeti's `Measure.eq_withDensity_charFunDensity`.
The orthonormal coordinates use TauCeti's `TauCeti.exists_linearEquiv_inner_eq_of_posDef`.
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
theorem TransverseFrame.minkowskiProduct_lightConeDirection_eq_zero (e : K.TransverseFrame)
    (b : Transverse) : ⟪K.lightConeDirection, (e.toLinearEquiv b : Lorentz.Vector)⟫ₘ = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).1

/-- Transverse frame vectors are orthogonal to the hadron momentum. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_momentum_eq_zero (e : K.TransverseFrame)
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

/-- Changing between identical frames is the identity. -/
@[simp]
theorem TransverseFrame.changeFrame_self (e : K.TransverseFrame) :
    e.changeFrame e = LinearIsometryEquiv.refl ℝ Transverse := by
  refine LinearIsometryEquiv.ext fun b => ?_
  apply e.toLinearEquiv.injective
  simp

/-- The inverse coordinate change exchanges the two frames. -/
@[simp]
theorem TransverseFrame.changeFrame_symm (e e' : K.TransverseFrame) :
    (e.changeFrame e').symm = e'.changeFrame e := by
  refine LinearIsometryEquiv.ext fun b => ?_
  apply e'.toLinearEquiv.injective
  rw [toLinearEquiv_changeFrame, ← e.toLinearEquiv_changeFrame e' ((e.changeFrame e').symm b),
    LinearIsometryEquiv.apply_symm_apply]

/-- Successive coordinate changes compose to a direct change between the endpoint frames. -/
@[simp]
theorem TransverseFrame.changeFrame_trans (e e' e'' : K.TransverseFrame) :
    (e'.changeFrame e'').trans (e.changeFrame e') = e.changeFrame e'' := by
  refine LinearIsometryEquiv.ext fun b => ?_
  apply e.toLinearEquiv.injective
  simp

variable (K)

/-- Choose orthonormal coordinates on the physical transverse plane. Nullness and
`P · n = 1` give a two-dimensional spacelike complement even for a null hadron momentum. -/
def transverseFrame : K.TransverseFrame := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hnP : ⟪K.lightConeDirection, K.momentum⟫ₘ = 1 :=
    (isSymm_toBilinForm_minkowskiProduct.eq _ _).trans K.lightConeDirection_normalized
  let L := lightConeBasisOfNull (B := minkowskiProduct.toBilinForm)
    K.lightConeDirection K.momentum K.lightConeDirection_null hnP K.lightConeDirection_normalized
  let B := -(minkowskiProduct.toBilinForm.restrict L.transverse)
  have hdim : Module.finrank ℝ L.transverse = Module.finrank ℝ Transverse := by
    rw [L.finrank_transverse_minkowskiProduct_eq_two]
    simp [Transverse]
  have hpos : B.toQuadraticMap.PosDef := by
    intro w hw
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, B, LinearMap.BilinForm.neg_apply,
      LinearMap.BilinForm.restrict_apply]
    exact neg_pos.mpr (L.minkowskiProduct_self_neg_of_mem_transverse w.property
      (fun hw0 => hw (Subtype.ext hw0)))
  have hsymm : B.IsSymm := (isSymm_toBilinForm_minkowskiProduct.restrict L.transverse).neg
  have hex := TauCeti.exists_linearEquiv_inner_eq_of_posDef hdim hpos hsymm
  let φ := hex.choose
  have hφ := hex.choose_spec
  have htransverse := transverse_lightConeBasisOfNull
    (B := minkowskiProduct.toBilinForm) K.lightConeDirection K.momentum
    K.lightConeDirection_null hnP K.lightConeDirection_normalized
  refine ⟨φ.symm.trans (LinearEquiv.ofEq _ _ htransverse), ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.coe_ofEq_apply]
  have h := hφ (φ.symm x) (φ.symm y)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
  exact neg_eq_iff_eq_neg.mp h.symm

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
  let e := lightFrontTransverseEquiv (a := 1) one_ne_zero 1
  have hpair (b c : Transverse) :
      ⟪(e b : Lorentz.Vector), (e c : Lorentz.Vector)⟫ₘ = -⟪b, c⟫_ℝ := by
    simp only [e, lightFrontTransverseEquiv_apply, minkowskiProduct_ofLightFront_left,
      transversePart_ofLightFront, zero_mul, zero_add, zero_sub]
  exact ⟨L, ⟨e, hpair⟩, rfl, rfl, lightFrontTransverseEquiv_apply one_ne_zero 1⟩

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : K.TransverseFrame)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- Integrate the field pairing over the supplied states at light-front separation
`s • K.lightConeDirection + e.toLinearEquiv b`. This profile represents the projected,
gauge-dressed bilocal when the application supplies the corresponding fields and states.
The reduction theorems require the state integral to converge at each separation. -/
def transverseProfile (p : ℝ × Transverse) : ℂ :=
  ∫ x, ⟪ψ K 0 (u x),
    ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ ∂μ

/-- The state integral defining the transverse bilocal. -/
theorem transverseProfile_apply (s : ℝ) (b : Transverse) :
    K.transverseProfile μ e ψ u (s, b) =
      ∫ x, ⟪ψ K 0 (u x),
        ψ K (s • K.lightConeDirection + e.toLinearEquiv b) (u x)⟫_ℂ ∂μ := (rfl)

/-- The profile in `e'` is the profile in `e` after changing transverse coordinates. -/
theorem transverseProfile_eq_comp_changeFrame (e' : K.TransverseFrame) :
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
theorem transverseIntegratedDensity_eq_of_frame (e' : K.TransverseFrame) (z : ℝ) :
    K.transverseIntegratedDensity μ e ψ u z = K.transverseIntegratedDensity μ e' ψ u z := by
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    K.transverseIntegratedDensity_def μ e' ψ u z,
    K.transverseProfile_eq_comp_changeFrame μ e ψ u e']
  simp_rw [← lightFrontFourier_comp_linearIsometry]
  rw [(e.changeFrame e').measurePreserving.integral_comp
    (e.changeFrame e').toHomeomorph.measurableEmbedding
    (fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))]

variable (r : X → Lorentz.Vector) (hr : Measurable fun x => K.frequency (r x))
  (hstate : ∀ (s : ℝ) (b : Transverse), Integrable (fun x => ⟪ψ K 0 (u x),
    ψ K (s • K.lightConeDirection + e.toLinearEquiv b) (u x)⟫_ℂ) μ)

include hstate in
private theorem integrable_transverseStateWeight :
    Integrable (fun x => (K.stateWeight (quarkAmplitudeOfField ψ u) x : ℝ)) μ := by
  have hzero := hstate 0 0
  simp only [zero_smul, map_zero, Submodule.coe_zero, zero_add] at hzero
  simpa only [coe_stateWeight, quarkAmplitudeOfField_apply, zero_smul, Complex.reCLM_apply,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] using
    Complex.reCLM.integrable_comp hzero

include hr hstate in
/-- The light-cone restriction of the transverse bilocal is the characteristic function
of the final-state spectrum at the opposite separation. -/
private theorem transverseProfile_zero_eq_charFun (s : ℝ)
    (hphase : ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x)) :
    K.transverseProfile μ e ψ u (s, 0) =
      charFun (K.spectralMeasure μ r (quarkAmplitudeOfField ψ u)) (-s) := by
  rw [K.transverseProfile_zero]
  have hA := aemeasurable_coe_nnreal_real_iff.mp
    (K.integrable_transverseStateWeight μ e ψ u hstate).aemeasurable
  apply K.lightConeProfile_eq_charFun μ r _ hr hA
  simpa using hphase

variable (hphase : ∀ s : ℝ, ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (u x) =
  Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (u x))

include hr hstate hphase in
/-- The bare transverse momentum integral gives `z` times the continuous inversion density of the
positive collinear spectrum. The state pairing is integrable at each separation, and the phase
hypothesis is the light-cone translation law of the projected field on the final states. -/
theorem transverseIntegratedDensity_eq_mul_charFunDensity (z : ℝ)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u z =
      z * (K.spectralMeasure μ r (quarkAmplitudeOfField ψ u)).charFunDensity z⁻¹ := by
  rw [K.transverseIntegratedDensity_def μ e ψ u z,
    inv_two_pi_sq_smul_integral_lightFrontFourier _ hφ _ hF hc]
  simp_rw [fun s => K.transverseProfile_zero_eq_charFun μ e ψ u r hr hstate s (hphase s),
    Mathematics.MeasureTheory.Measure.charFunDensity_eq_integral_charFun_neg, div_eq_mul_inv,
    mul_assoc]

include hr hstate hphase in
/-- Under the light-cone translation law and transverse inversion hypotheses, the density is
pointwise nonnegative at nonnegative fractions. -/
theorem transverseIntegratedDensity_nonneg {z : ℝ} (hz : 0 ≤ z)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    0 ≤ K.transverseIntegratedDensity μ e ψ u z := by
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hstate hphase z hφ hF hc]
  exact mul_nonneg hz (Measure.charFunDensity_nonneg _)

include hr hstate hphase in
/-- The causal spectrum forces the transverse momentum integral to vanish off `[0, 1]`
wherever transverse Fourier inversion applies. -/
theorem transverseIntegratedDensity_eq_zero_of_notMem_Icc
    (hX : ∀ᵐ x ∂μ, Lorentz.Vector.causallyFollows 0 (r x))
    {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u z = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hz
  have hinv : z⁻¹ < 1 :=
    hz.elim (fun h => (inv_neg_iff.mpr h).trans zero_lt_one) inv_lt_one_of_one_lt₀
  have hnull : K.spectralMeasure μ r (quarkAmplitudeOfField ψ u) (Iio (1 : ℝ)) = 0 := by
    simpa only [ae_iff, not_le, Iio_def] using
      K.ae_one_le_spectralMeasure μ r (quarkAmplitudeOfField ψ u) hr hX
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hstate hphase z hφ hF hc,
    Mathematics.MeasureTheory.Measure.charFunDensity_eqOn_zero_of_measure_zero
      isOpen_Iio hnull hinv, Pi.zero_apply, mul_zero]

include hr hstate hphase in
/-- The transverse momentum integral and the collinear density agree almost everywhere on
`(0, 1]` under the light-cone translation law and the causal spectrum condition `0 ≤ r x`
almost everywhere on the final states. Integrability of the pairing at the origin makes the
spectrum finite, and Fourier inversion recovers its Lebesgue density. -/
theorem transverseIntegratedDensity_ae_eq_collinearDensity
    (hX : ∀ᵐ x ∂μ, Lorentz.Vector.causallyFollows 0 (r x))
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hline : Integrable fun s : ℝ => K.transverseProfile μ e ψ u (s, 0))
    (hreg : ∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 1),
      (Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u)) ∧
      ContinuousAt (fun b : Transverse => ∫ s : ℝ,
        Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    K.transverseIntegratedDensity μ e ψ u =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      K.collinearDensity μ r (quarkAmplitudeOfField ψ u) := by
  let ν := K.spectralMeasure μ r (quarkAmplitudeOfField ψ u)
  have : IsFiniteMeasure ν :=
    (K.isFiniteMeasure_spectralMeasure_iff μ r _ hr).mpr <|
      hasFiniteIntegral_iff_ofNNReal.mp
        (K.integrable_transverseStateWeight μ e ψ u hstate).hasFiniteIntegral
  have hchar : Integrable (charFun ν) :=
    ((Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg).mp
      (hline.congr (ae_of_all _ fun s =>
        K.transverseProfile_zero_eq_charFun μ e ψ u r hr hstate s (hphase s)))
  have hν := Measure.eq_withDensity_charFunDensity hchar
  have hac : ν ≪ volume := by
    rw [hν]
    exact withDensity_absolutelyContinuous _ _
  have hrn : ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
    nth_rw 1 [hν]
    exact Measure.rnDeriv_withDensity volume
      Measure.continuous_charFunDensity.measurable.ennreal_ofReal
  have hrnInv := ae_of_ae_map measurable_inv.aemeasurable
    ((Mathematics.MeasureTheory.Measure.AbsolutelyContinuous.map_inv
      Measure.AbsolutelyContinuous.rfl).ae_le hrn)
  have hD := K.collinearDensity_ae_eq_mul μ r (quarkAmplitudeOfField ψ u)
    (K.ae_one_le_spectralMeasure μ r (quarkAmplitudeOfField ψ u) hr hX) hac
  filter_upwards [hD, ae_restrict_of_ae hrnInv, hreg] with z hDz hrnz hzreg
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hstate hphase z hφ
    hzreg.1 hzreg.2, hDz, hrnz, ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg _)]

/-- Integrable state pairings, light-cone translation, a causal spectrum and pointwise transverse
Fourier inversion give a fragmentation density with physical support and nonnegativity. -/
theorem assumptions_transverseIntegratedDensity {Hadr Flav : Type}
    (C : Hadr → Flav → ℝ → FragCorrelator Hadr Flav)
    (m : Hadr → Flav → ℝ → Measure X)
    (p : Hadr → Flav → ℝ → X → Lorentz.Vector)
    (frame : ∀ h i Q, (C h i Q).TransverseFrame)
    (field : FragCorrelator Hadr Flav → Lorentz.Vector → H →ₗ[ℂ] E)
    (states : Hadr → Flav → ℝ → X → H)
    (hfreq : ∀ h i Q, Measurable fun x => (C h i Q).frequency (p h i Q x))
    (hstate : ∀ h i Q (s : ℝ) (b : Transverse),
      Integrable (fun x => ⟪field (C h i Q) 0 (states h i Q x),
        field (C h i Q) (s • (C h i Q).lightConeDirection + (frame h i Q).toLinearEquiv b)
          (states h i Q x)⟫_ℂ) (m h i Q))
    (hcausal : ∀ h i Q, ∀ᵐ x ∂m h i Q, Lorentz.Vector.causallyFollows 0 (p h i Q x))
    (htranslation : ∀ h i Q (s : ℝ), ∀ᵐ x ∂m h i Q,
      field (C h i Q) (s • (C h i Q).lightConeDirection) (states h i Q x) =
        Complex.exp (↑(-s * (C h i Q).frequency (p h i Q x)) * Complex.I) •
          field (C h i Q) 0 (states h i Q x))
    (hprofile : ∀ h i Q,
      Integrable ((C h i Q).transverseProfile (m h i Q) (frame h i Q) field (states h i Q)))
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
      (p h i Q) (hfreq h i Q) (hstate h i Q) (htranslation h i Q) (hcausal h i Q)
      (by grind) (hprofile h i Q) hF hc
  nonneg h i z Q hz _ := by
    by_cases hz0 : z = 0
    · simp [hz0]
    obtain ⟨hF, hc⟩ := hinversion h i Q z hz0
    exact (C h i Q).transverseIntegratedDensity_nonneg _ _ _ _
      (p h i Q) (hfreq h i Q) (hstate h i Q) (htranslation h i Q) hz (hprofile h i Q) hF hc

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
