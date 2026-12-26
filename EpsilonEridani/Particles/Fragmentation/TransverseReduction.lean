/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Collinear
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Fourier
public import TauCeti.Analysis.Bochner.CharFun.Inversion
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import EpsilonEridani.Relativity.LightConeBasis
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Transverse reduction of the regular quark fragmentation correlator

Integrating the light-front transform of the projected, gauge-dressed final-state bilocal
over the Fourier transverse momentum sets the transverse separation to zero. The same
field and states then give the positive collinear spectrum. At `ω = 1/z` its frequency
density is multiplied by `z`, in the quark normalization of `FragCorrelator.collinearDensity`.

This is the formal bare reduction under the stated integrability and continuity hypotheses.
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
structure TransverseFrame {Hadron Flavor : Type*} (K : FragCorrelator Hadron Flavor) where
  /-- The coordinate equivalence onto the full Minkowski transverse plane. -/
  toLinearEquiv : Transverse ≃ₗ[ℝ] minkowskiProduct.toBilinForm.orthogonal
    (Submodule.span ℝ {K.lightConeDirection, K.momentum})
  /-- In these coordinates the Minkowski pairing is the negative Euclidean inner product. -/
  minkowskiProduct_eq (b c : Transverse) :
    ⟪(toLinearEquiv b : Lorentz.Vector), (toLinearEquiv c : Lorentz.Vector)⟫ₘ =
      -⟪b, c⟫_ℝ

variable {Hadron Flavor : Type*} (K : FragCorrelator Hadron Flavor)

/-- Complete the conjugate null direction to a light-cone basis by subtracting the
component of the hadron momentum along that direction that gives it a nonzero square. -/
private def lightConeBasis :
    LinearMap.BilinForm.LightConeBasis (minkowskiProduct (d := 3)).toBilinForm where
  nPlus := K.lightConeDirection
  nMinus := K.momentum - (⟪K.momentum, K.momentum⟫ₘ / 2) • K.lightConeDirection
  nPlus_nPlus_eq_zero := K.lightConeDirection_null
  nMinus_nMinus_eq_zero := by
    rw [ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_sub_self,
      minkowskiProduct_smul_self]
    simp [map_smul, smul_eq_mul, K.lightConeDirection_null, K.lightConeDirection_normalized]
    ring
  nPlus_nMinus_eq_one := by
    rw [ContinuousLinearMap.toBilinForm_apply]
    simp [map_sub, map_smul, smul_eq_mul, K.lightConeDirection_null,
      minkowskiProduct_symm K.lightConeDirection K.momentum, K.lightConeDirection_normalized]
  nMinus_nPlus_eq_one := by
    rw [ContinuousLinearMap.toBilinForm_apply]
    simp [map_sub, map_smul, smul_eq_mul, K.lightConeDirection_null,
      K.lightConeDirection_normalized]

private theorem lightConeBasis_transverse :
    K.lightConeBasis.transverse = minkowskiProduct.toBilinForm.orthogonal
      (Submodule.span ℝ {K.lightConeDirection, K.momentum}) := by
  ext v
  rw [LinearMap.BilinForm.LightConeBasis.transverse_def,
    LinearMap.BilinForm.LightConeBasis.longitudinal_def]
  simp only [LinearMap.BilinForm.mem_orthogonal_span_pair_iff,
    ContinuousLinearMap.toBilinForm_apply, lightConeBasis, map_sub, map_smul]
  constructor <;> rintro ⟨hn, hp⟩ <;> exact ⟨hn, by simpa [hn] using hp⟩

/-- Choose orthonormal coordinates on the physical transverse plane. Nullness and
`P · n = 1` give a two-dimensional spacelike complement even for a null hadron momentum. -/
def transverseFrame : K.TransverseFrame := by
  let W := K.lightConeBasis.transverse
  letI core : InnerProductSpace.Core ℝ W := minkowskiTransverseInnerProductCore K.lightConeBasis
  letI normed : NormedAddCommGroup W := core.toNormedAddCommGroup
  letI : SeminormedAddCommGroup W := normed.toSeminormedAddCommGroup
  letI : InnerProductSpace ℝ W :=
    InnerProductSpace.ofCore (𝕜 := ℝ) (F := W) inferInstance
  let b := (stdOrthonormalBasis ℝ W).reindex
    (finCongr K.lightConeBasis.finrank_transverse_minkowskiProduct_eq_two)
  let e := b.repr.symm
  refine ⟨e.toLinearEquiv.trans (LinearEquiv.ofEq _ _ K.lightConeBasis_transverse), ?_⟩
  intro x y
  exact (neg_eq_iff_eq_neg.mp (e.inner_map_map x y))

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
  let f : Transverse →ₗ[ℝ] Lorentz.Vector :=
    { toFun := ofLightFront 0 0
      map_add' := fun x y => by simpa using ofLightFront_add 0 0 0 0 x y
      map_smul' := fun r x => by simpa using ofLightFront_smul r 0 0 x }
  have hf (b : Transverse) : f b = ofLightFront 0 0 b := rfl
  let g := LinearMap.codRestrict (minkowskiProduct.toBilinForm.orthogonal
    (Submodule.span ℝ {L.lightConeDirection, L.momentum})) f (fun b => by
      rw [LinearMap.BilinForm.mem_orthogonal_span_pair_iff, hf]
      simp [L])
  have hg_apply (b : Transverse) : (g b : Lorentz.Vector) = ofLightFront 0 0 b := by
    rw [LinearMap.codRestrict_apply, hf]
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => ?_, fun v => ⟨v.val.transversePart, ?_⟩⟩
    · have hT := congrArg (fun v => (Subtype.val v : Lorentz.Vector).transversePart) h
      simpa only [hg_apply, transversePart_ofLightFront] using hT
    · have hv := v.property
      simp only [LinearMap.BilinForm.mem_orthogonal_span_pair_iff,
        ContinuousLinearMap.toBilinForm_apply,
        L, minkowskiProduct_ofLightFront_left, zero_mul, one_mul, inner_zero_left, sub_zero,
        zero_add] at hv
      have hminus : v.val.minusComponent = 0 := by linarith [hv.1, hv.2]
      apply Subtype.ext
      simpa only [hg_apply, hv.1, hminus] using
        ofLightFront_plusComponent_minusComponent_transversePart v.val
  refine ⟨L, ⟨LinearEquiv.ofBijective g hg, ?_⟩, rfl, rfl, fun _ => rfl⟩
  intro b c
  simp [LinearEquiv.ofBijective_apply, hg_apply]

variable {Hadron Flavor H X E : Type*} [AddCommGroup H] [Module ℂ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : FragCorrelator Hadron Flavor) (μ : Measure X)
  (e : K.TransverseFrame)
  (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)

/-- The projected final-state bilocal at light-front separation
`s • K.lightConeDirection + e.toLinearEquiv b`. -/
def transverseProfile (p : ℝ × Transverse) : ℂ :=
  ∫ x, ⟪ψ K 0 (u x),
    ψ K (p.1 • K.lightConeDirection + e.toLinearEquiv p.2) (u x)⟫_ℂ ∂μ

/-- The state integral defining the transverse bilocal. -/
theorem transverseProfile_apply (s : ℝ) (b : Transverse) :
    K.transverseProfile μ e ψ u (s, b) =
      ∫ x, ⟪ψ K 0 (u x),
        ψ K (s • K.lightConeDirection + e.toLinearEquiv b) (u x)⟫_ℂ ∂μ := (rfl)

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
/-- The transverse-integrated candidate is pointwise nonnegative at any physical
fraction where the regular transverse inversion hypotheses hold. -/
theorem transverseIntegratedDensity_nonneg {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1)
    (hφ : Integrable (K.transverseProfile μ e ψ u))
    (hF : Integrable fun k => lightFrontFourier z⁻¹ k (K.transverseProfile μ e ψ u))
    (hc : ContinuousAt (fun b : Transverse => ∫ s : ℝ,
      Complex.exp (↑(z⁻¹ * s) * Complex.I) * K.transverseProfile μ e ψ u (s, b)) 0) :
    0 ≤ K.transverseIntegratedDensity μ e ψ u z := by
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hA hphase hz hφ hF hc]
  exact mul_nonneg hz.1.le (Measure.charFunDensity_nonneg _)

include hr hA hphase in
/-- The transverse momentum integral and the collinear density extracted from the final-state
spectrum agree almost everywhere on the physical fraction interval. The regularity assumptions
allow Fourier inversion in the transverse variables and identify the longitudinal inversion
integral with the Lebesgue density of the positive spectrum. -/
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
  have hrn : ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
    nth_rw 1 [hdens]
    exact Measure.rnDeriv_withDensity volume
      Measure.continuous_charFunDensity.measurable.ennreal_ofReal
  have hinv : (volume : Measure ℝ).map (fun ω : ℝ => ω⁻¹) ≪ volume := by
    rw [map_inv_eq_withDensity Measure.AbsolutelyContinuous.rfl]
    exact withDensity_absolutelyContinuous _ _
  have hrnInv := ae_of_ae_map measurable_inv.aemeasurable (hinv.ae_le hrn)
  have hD := K.collinearDensity_ae_eq_mul μ r (quarkAmplitudeOfField ψ u)
    (K.ae_one_le_spectralMeasure μ r (quarkAmplitudeOfField ψ u) hr hX) hac
  filter_upwards [hD, ae_restrict_of_ae hrnInv, hreg, ae_restrict_mem measurableSet_Ioc]
    with z hDz hrnz hzreg hz
  rw [K.transverseIntegratedDensity_eq_mul_charFunDensity μ e ψ u r hr hA hphase hz hφ
    hzreg.1 hzreg.2, hDz, hrnz, ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg _)]

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
