/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.MomentumTransferBound
import EpsilonEridani.Relativity.Causality.CausallyFollowsExtensions
import EpsilonEridani.Relativity.LightConeBasis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PhyslibAlpha.Relativity.Causality.LightCone

/-!
# A diffractive spectrum with a Lebesgue density

The hypotheses of the operator representation of the diffractive parton distributions admit a
non-zero density (`exists_operator_diffractiveDensity_ne_zero`). In the model the states are the
functions of the four-momentum, on which a translation by `b` acts as multiplication by
`exp(i k · b)`, and the final states are the evaluations at a momentum, which are generalised
momentum eigenstates. The field takes the target to the constant function, so that every final
state has the same amplitude. The final states are labelled by the values of `(β, ξ, t)` in a box,
with the target recovered at its own mass, and the diffractive spectrum is the Lebesgue measure on
the box.

The model also shows the effect of a change of factorisation scheme with a convolution
(`exists_val_ofFinalStates_eq_one_sub_log`). For two flavours with the same amplitude and the kernel
`δᵢⱼ δ(1 - z) + Kᵢⱼ`, where only `K₀₁ = 1` is non-zero, the density `1` of the flavour `0` on the
box becomes `1 - log β`.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory Lorentz.Vector Set PDF
open QFT.Factorization QFT.Factorization.Convolution
open LinearMap.BilinForm.LightConeBasis (minkowskiAxis)
open scoped ENNReal InnerProductSpace

/-- Translations acting on functions of the four-momentum by the phase `exp(i k · b)`. -/
private def modelTranslation :
    Representation ℂ (Multiplicative Lorentz.Vector) (Lorentz.Vector → ℂ) where
  toFun b := LinearMap.pi fun k =>
    Complex.exp (↑⟪k, b.toAdd⟫ₘ * Complex.I) • LinearMap.proj k
  map_one' := by
    ext f k
    simp
  map_mul' b c := by
    refine LinearMap.ext fun f => funext fun k => ?_
    simp [add_mul, Complex.exp_add, mul_assoc]

private theorem modelTranslation_apply (b : Lorentz.Vector) (f : Lorentz.Vector → ℂ)
    (k : Lorentz.Vector) : modelTranslation (Multiplicative.ofAdd b) f k =
      Complex.exp (↑⟪k, b⟫ₘ * Complex.I) * f k := by
  simp [modelTranslation]

/-- The final state of momentum `k`: the evaluation at `k`. -/
private def modelFinalState (k : Lorentz.Vector) : MomentumEigenfunctional modelTranslation k :=
  ⟨LinearMap.proj k, fun a v => modelTranslation_apply a v k⟩

open scoped Classical in
/-- The target of momentum `P`: the function supported at `P`. -/
private def modelTarget (P : Lorentz.Vector) : MomentumEigenstate modelTranslation P :=
  ⟨Pi.single P 1, fun a => by
    ext k
    rw [modelTranslation_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = P
    · rw [hk]
    · simp [Pi.single_eq_of_ne hk]⟩

private theorem modelTarget_apply_self (P : Lorentz.Vector) : (modelTarget P).val P = 1 := by
  simp [modelTarget]

/-- The field: at the origin it takes a state to the constant function with its value at `P`. -/
private def modelField (P : Lorentz.Vector) (_ : Unit) (y : Lorentz.Vector) :
    Module.End ℂ (Lorentz.Vector → ℂ) :=
  LinearMap.pi fun k => Complex.exp (↑⟪k - P, y⟫ₘ * Complex.I) • LinearMap.proj P

private theorem modelField_apply (P : Lorentz.Vector) (c : Unit) (y : Lorentz.Vector)
    (f : Lorentz.Vector → ℂ) (k : Lorentz.Vector) :
    modelField P c y f k = Complex.exp (↑⟪k - P, y⟫ₘ * Complex.I) * f P := by
  simp [modelField]

private theorem modelField_covariant (P : Lorentz.Vector) (c : Unit) (b : Lorentz.Vector)
    (w : Lorentz.Vector → ℂ) :
    modelField P c b (modelTranslation (Multiplicative.ofAdd b) w) =
      modelTranslation (Multiplicative.ofAdd b) (modelField P c 0 w) := by
  ext k
  rw [modelField_apply, modelTranslation_apply, modelTranslation_apply, modelField_apply,
    ← mul_assoc, ← Complex.exp_add, map_zero]
  simp [← add_mul]

/-- The box of values of `(β, ξ, t)`. For `ξ < 1 / 2` and a target of unit mass it lies below the
kinematic boundary in `t`. -/
private def modelBox : Set (ℝ × ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 (1 / 2) ×ˢ Ioo (-2) (-1)

/-- A target at rest, of unit mass, can be found again at every `(ξ, t)` of the box. -/
private theorem exists_target_momentum {ξ t : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) (1 / 2))
    (ht : t ∈ Ioo (-2 : ℝ) (-1)) : ∃ p' : Lorentz.Vector, ⟪p', p'⟫ₘ = 1 ∧
      lightConeFractionLost (basis (Sum.inl 0)) (minkowskiAxis (d := 3) 2).nMinus p' = ξ ∧
      ⟪basis (Sum.inl 0) - p', basis (Sum.inl 0) - p'⟫ₘ = t := by
  have hbound : t ≤ QFT.Scattering.DIS.Diffractive.tMin 1 1 ξ := by
    rw [QFT.Scattering.DIS.Diffractive.tMin_self,
      QFT.Scattering.DIS.Diffractive.le_tMinElastic_iff, div_le_iff₀ (by linarith [hξ.2])]
    nlinarith [hξ.1, hξ.2, ht.2]
  obtain ⟨K, hK, -, -, hMY, hxi, -, htK⟩ :=
    QFT.Scattering.DIS.Diffractive.Kinematics.exists_tMom_eq_of_le_tMin
      (g := (minkowskiProduct (d := 3)).toBilinForm) (P := basis (Sum.inl 0)) (M := 1) (MY := 1)
      (e := basis (Sum.inr 0))
      (fun x y h => by simpa [minkowskiProduct_symm y x] using h) (minkowskiAxis 2)
      (by simp [basis_apply]) (by simp) 0 0 (by simp [basis_apply]) (by simp)
      (by linarith [hξ.2]) hbound
  have hvars := diffractiveVariables_snd_eq (minkowskiAxis 2) K 0
  rw [hK, hxi, htK] at hvars
  simp only [Prod.ext_iff, diffractiveVariables_snd_fst, diffractiveVariables_snd_snd] at hvars
  refine ⟨K.pPrime, ?_, hvars⟩
  simpa [QFT.Scattering.DIS.Diffractive.Kinematics.MY2_def] using hMY

/-- The target momentum of the model: unit mass, at rest. -/
private def modelP : Lorentz.Vector := basis (Sum.inl 0)

/-- The light-like direction of the model. -/
private def modelN : Lorentz.Vector := (minkowskiAxis (d := 3) 2).nMinus

private theorem modelP_sq : ⟪modelP, modelP⟫ₘ = 1 := by simp [modelP]

private theorem modelP_modelN_pos : 0 < ⟪modelP, modelN⟫ₘ := by
  simp [modelP, modelN, basis_apply]

private theorem causallyFollows_modelN : causallyFollows 0 modelN :=
  LinearMap.BilinForm.LightConeBasis.causallyFollows_zero_minkowskiAxis_nMinus 2

open scoped Classical in
/-- The momentum of the recovered target at the point `q = (β, ξ, t)` of the box. -/
private def modelRecovered (q : ℝ × ℝ × ℝ) : Lorentz.Vector :=
  if h : q ∈ modelBox then (exists_target_momentum h.2.1 h.2.2).choose else 0

private theorem modelRecovered_spec {q : ℝ × ℝ × ℝ} (hq : q ∈ modelBox) :
    ⟪modelRecovered q, modelRecovered q⟫ₘ = 1 ∧
      lightConeFractionLost modelP modelN (modelRecovered q) = q.2.1 ∧
      ⟪modelP - modelRecovered q, modelP - modelRecovered q⟫ₘ = q.2.2 := by
  rw [modelRecovered, dite_eq_left hq]
  exact (exists_target_momentum hq.2.1 hq.2.2).choose_spec

/-- The momentum of the final state at `q = (β, ξ, t)`. Besides the recovered target it contains a
system with the fraction `ξ (1 - β)` of the target momentum. -/
private def modelMomentum (q : ℝ × ℝ × ℝ) : Lorentz.Vector :=
  modelRecovered q + (q.2.1 * (1 - q.1)) • modelP

private theorem isTargetLike_model {q : ℝ × ℝ × ℝ} (hq : q ∈ modelBox) :
    IsTargetLike modelP ⟪modelP, modelP⟫ₘ (modelRecovered q) (modelMomentum q) := by
  obtain ⟨hsq, hfrac, -⟩ := modelRecovered_spec hq
  have hPN := modelP_modelN_pos
  refine ⟨modelP_sq ▸ one_pos, ?_, ?_, (modelP_sq.trans hsq.symm).le, (hsq.trans modelP_sq.symm).le⟩
  · refine causallyFollows_zero_of_minkowskiProduct_pos causallyFollows_modelN
      (hsq ▸ zero_le_one) ?_
    rw [lightConeFractionLost_def, div_eq_iff hPN.ne', map_sub, sub_apply] at hfrac
    nlinarith [hq.2.1.2]
  · have hc : 0 ≤ q.2.1 * (1 - q.1) := mul_nonneg hq.2.1.1.le (sub_nonneg.2 hq.1.2.le)
    have hP := causallyFollows_zero_of_minkowskiProduct_pos causallyFollows_modelN
      (modelP_sq ▸ zero_le_one) hPN
    refine (Minkowski.causallyFollows_iff_displacement _ _).2 ?_
    rw [causallyFollows_zero_iff] at hP ⊢
    simp only [modelMomentum, add_sub_cancel_left, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨mul_nonneg hc (mul_nonneg hc hP.1), mul_nonneg hc hP.2⟩

/-- The final states are labelled by their diffractive variables. -/
private theorem diffractiveVariables_model {q : ℝ × ℝ × ℝ} (hq : q ∈ modelBox) :
    diffractiveVariables modelP modelN (modelRecovered q) (modelMomentum q) = q := by
  obtain ⟨-, hfrac, ht⟩ := modelRecovered_spec hq
  have hx : lightConeFractionLost modelP modelN (modelMomentum q) = q.2.1 * q.1 := by
    rw [modelMomentum, lightConeFractionLost_add, hfrac, map_smul, smul_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ modelP_modelN_pos.ne']
    ring
  rw [diffractiveVariables_def, hx, hfrac, ht, mul_div_cancel_left₀ _ hq.2.1.1.ne']

private theorem measurableSet_modelBox : MeasurableSet modelBox :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

/-- All final states are selected, with the recovered target. -/
private def modelSelection : TargetSelection modelP ⟪modelP, modelP⟫ₘ
    (volume.restrict modelBox) modelMomentum where
  states := univ
  momentum := modelRecovered
  measurableSet_states := MeasurableSet.univ
  momentum_of_notMem ω hω := (hω (mem_univ ω)).elim
  isTargetLike := (ae_restrict_mem measurableSet_modelBox).mono fun _ hq _ => isTargetLike_model hq

private theorem modelSelection_states : modelSelection.states = univ := rfl

/-- The matrix elements of the model field between the target and the final states. -/
private def modelAmplitude (q : ℝ × ℝ × ℝ) : EuclideanSpace ℂ Unit :=
  quarkMatrixElement (modelField modelP) (modelFinalState (modelMomentum q)).val
    (modelTarget modelP).val 0

private theorem enorm_modelAmplitude (q : ℝ × ℝ × ℝ) : ‖modelAmplitude q‖ₑ = 1 := by
  rw [← ofReal_norm, EuclideanSpace.norm_eq]
  simp [modelAmplitude, modelFinalState, modelField_apply, modelTarget_apply_self]

private theorem diffractiveVariables_model_ae_eq :
    (fun q => diffractiveVariables modelP modelN (modelSelection.momentum q) (modelMomentum q))
      =ᵐ[volume.restrict modelBox] id :=
  (ae_restrict_mem measurableSet_modelBox).mono fun _ => diffractiveVariables_model

/-- All final states have the amplitude `1`, so the spectrum is the Lebesgue measure on the box. -/
private theorem diffractiveSpectrum_model :
    diffractiveSpectrum modelN modelAmplitude modelSelection = volume.restrict modelBox := by
  rw [diffractiveSpectrum_def, finalStateMeasure_def]
  simp only [enorm_modelAmplitude, one_pow, modelSelection_states, Measure.restrict_univ]
  rw [← Pi.one_def, withDensity_one, Measure.map_congr diffractiveVariables_model_ae_eq,
    Measure.map_id]

private theorem modelBox_subset : modelBox ⊆ diffractiveRegion := fun _ hq =>
  mem_diffractiveRegion_iff.2
    ⟨Ioo_subset_Ioc_self hq.1, ⟨hq.2.1.1, by linarith [hq.2.1.2]⟩, by linarith [hq.2.2.2]⟩

/-- The diffractive density of the model is `1` on the box and `0` outside. -/
private theorem diffractiveDensity_model_ae_eq :
    diffractiveDensity modelN modelAmplitude modelSelection =ᵐ[volume] modelBox.indicator 1 := by
  have hind : diffractiveRegion.indicator (modelBox.indicator (1 : ℝ × ℝ × ℝ → ℝ)) =
      modelBox.indicator 1 := by
    rw [indicator_indicator, inter_eq_right.2 modelBox_subset]
  rw [← hind]
  refine diffractiveDensity_ae_eq_indicator
    (measurable_one.indicator measurableSet_modelBox).aemeasurable
    (.of_forall fun q _ => indicator_nonneg (fun _ _ => zero_le_one) q) ?_
  have hofReal : (fun q => ENNReal.ofReal (modelBox.indicator (1 : ℝ × ℝ × ℝ → ℝ) q)) =
      modelBox.indicator 1 := by
    ext q
    by_cases h : q ∈ modelBox <;> simp [h]
  rw [diffractiveSpectrum_model, hofReal, withDensity_indicator_one measurableSet_modelBox,
    Measure.restrict_restrict measurableSet_diffractiveRegion,
    Measure.restrict_restrict measurableSet_modelBox, inter_comm]

/-- **The operator representation admits a non-zero diffractive density.** There are a field with
the translation law, a target, and generalised final states of definite momentum, all selected with
the target recovered at its own mass, that satisfy the hypotheses of
`restrictedQuarkBilocal_inter_preimage_eq_setIntegral` and whose diffractive spectrum has a Lebesgue
density that does not vanish almost everywhere. -/
theorem exists_operator_diffractiveDensity_ne_zero :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℂ H)
      (U : Representation ℂ (Multiplicative Lorentz.Vector) H) (P n : Lorentz.Vector)
      (ψ : Unit → Lorentz.Vector → Module.End ℂ H) (u : MomentumEigenstate U P)
      (μ : Measure (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ → Lorentz.Vector)
      (X : (ω : ℝ × ℝ × ℝ) → MomentumEigenfunctional U (p ω))
      (T : TargetSelection P ⟪P, P⟫ₘ μ p),
      causallyFollows 0 n ∧ 0 < ⟪P, n⟫ₘ ∧
      (∀ c b w, ψ c b (U (Multiplicative.ofAdd b) w) = U (Multiplicative.ofAdd b) (ψ c 0 w)) ∧
      T.states = univ ∧
      AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω)) μ ∧
      AEMeasurable (fun ω => ‖quarkMatrixElement ψ (X ω).val u.val 0‖ₑ) μ ∧
      (∀ᵐ ω ∂μ, lightConeFractionLost P n (T.momentum ω) ≠ 0) ∧
      diffractiveSpectrum n (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) T ≪ volume ∧
      ¬ diffractiveDensity n (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) T =ᵐ[volume] 0 := by
  refine ⟨_, inferInstance, inferInstance, modelTranslation, modelP, modelN, modelField modelP,
    modelTarget modelP, volume.restrict modelBox, modelMomentum,
    fun q => modelFinalState (modelMomentum q), modelSelection, causallyFollows_modelN,
    modelP_modelN_pos, modelField_covariant modelP, rfl,
    aemeasurable_id.congr diffractiveVariables_model_ae_eq.symm,
    aemeasurable_const.congr (.of_forall fun q => (enorm_modelAmplitude q).symm),
    (ae_restrict_mem measurableSet_modelBox).mono fun q hq => ?_,
    diffractiveSpectrum_model.le.absolutelyContinuous.trans
      Measure.restrict_le_self.absolutelyContinuous, fun hzero => ?_⟩
  · exact (modelRecovered_spec hq).2.1.trans_ne hq.2.1.1.ne'
  · have hnull : volume modelBox = 0 := by
      refine measure_mono_null (fun q hq => ?_)
        (ae_iff.1 (diffractiveDensity_model_ae_eq.symm.trans hzero))
      simp [hq]
    have hopen : IsOpen modelBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    exact (hopen.measure_pos volume ⟨(1 / 2, 1 / 4, -3 / 2), by norm_num [modelBox]⟩).ne' hnull

/-! ### A change of scheme -/

/-- The version of the density of the model that is `1` on the box, for two flavours with the same
amplitude. -/
private def modelVersion : DiffractiveDensityVersion modelN modelSelection
    fun (_ : Fin 2) (_ : ℝ) => modelAmplitude where
  val _ _ := modelBox.indicator 1
  ae_eq _ _ := diffractiveDensity_model_ae_eq.symm
  support _ _ _ hq := indicator_of_notMem (fun h => hq (modelBox_subset h)) _

private theorem modelVersion_slice_apply (ξ t : ℝ) (f : Fin 2) (β μ2 : ℝ) :
    modelVersion.slice ξ t f β μ2 = modelBox.indicator (1 : ℝ × ℝ × ℝ → ℝ) (β, ξ, t) := by
  rw [DiffractiveDensityVersion.slice_apply, modelVersion]

private theorem modelVersion_slice_mem (ξ t : ℝ) :
    modelVersion.slice ξ t ∈ RenormalizationKernel.locallyBoundedOnIoc (Fin 2) := by
  simp only [RenormalizationKernel.mem_locallyBoundedOnIoc_iff, modelVersion_slice_apply]
  refine fun f μ2 => ⟨?_, fun β hβ => ?_, fun _ _ => ⟨1, fun β _ => ?_⟩⟩
  · exact (measurable_one.indicator measurableSet_modelBox).comp measurable_prodMk_right
  · exact indicator_of_notMem
      (fun h => hβ (mem_diffractiveRegion_iff.1 (modelBox_subset h)).1) _
  · by_cases h : (β, ξ, t) ∈ modelBox <;> simp [h]

/-- The convolution of the constant kernel `1` with the density of the model is
`∫_β^1 dz / z = -log β`. -/
private theorem convolve_one_modelVersion {β ξ t : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Ioo (0 : ℝ) (1 / 2)) (ht : t ∈ Ioo (-2 : ℝ) (-1)) (f : Fin 2) (μ2 : ℝ) :
    (CoefficientFunctional.ofRegular fun _ => 1).convolve
      (fun y => modelVersion.slice ξ t f y μ2) β = -Real.log β := by
  have h : EqOn (fun z => (1 : ℝ) * mellinTestFunction (fun y => modelVersion.slice ξ t f y μ2) β z)
      ((Ioc β 1).indicator fun z => z⁻¹) (Icc 0 1) := fun z hz => by
    simp only [one_mul, mellinTestFunction_eq_ite, modelVersion_slice_apply]
    rcases lt_or_ge β z with hβz | hβz
    · have hz0 := hβ.1.trans hβz
      have hmem : (β / z, ξ, t) ∈ modelBox := ⟨⟨div_pos hβ.1 hz0, (div_lt_one hz0).2 hβz⟩, hξ, ht⟩
      rw [ite_eq_left hβz.le, indicator_of_mem hmem,
        indicator_of_mem (show z ∈ Ioc β 1 from ⟨hβz, hz.2⟩)]
      simp
    · rw [indicator_of_notMem fun h : z ∈ Ioc β 1 => hβz.not_gt h.1]
      split_ifs with hle
      · obtain rfl := le_antisymm hle hβz
        have hmem : (β / β, ξ, t) ∉ modelBox := fun h => by
          simpa [div_self hβ.1.ne'] using h.1.2
        rw [indicator_of_notMem hmem, zero_div]
      · rfl
  rw [CoefficientFunctional.convolve_def, CoefficientFunctional.ofRegular_apply,
    setIntegral_congr_fun measurableSet_Icc h, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hβ.1.le)),
    ← intervalIntegral.integral_of_le hβ.2.le, integral_inv_of_pos hβ.1 one_pos, one_div,
    Real.log_inv]

/-- **Diffractive distributions in a scheme with a convolution.** There are amplitudes of two
flavours, with a version of their densities that is `1` on a box of values of `(β, ξ, t)`, for which
the scheme with the kernel `δᵢⱼ δ(1 - z) + Kᵢⱼ`, where only `K₀₁ = 1` is non-zero, is defined. In
that scheme the distribution of the flavour `0` on the box is `1 - log β`. -/
theorem exists_val_ofFinalStates_eq_one_sub_log :
    ∃ (P n : Lorentz.Vector) (μ : Measure (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ → Lorentz.Vector)
      (T : TargetSelection P ⟪P, P⟫ₘ μ p)
      (A : Fin 2 → ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℂ Unit) (D : DiffractiveDensityVersion n T A)
      (hK : ∀ i j : Fin 2, ∀ _ : ℝ,
        IntegrableOn (fun _ : ℝ => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) (Icc 0 1))
      (hK2 : ∀ i j k : Fin 2, ∀ _ : ℝ, (fun _ : ℝ => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) = 0 ∨
        (fun _ : ℝ => if j = 0 ∧ k = 1 then (1 : ℝ) else 0) = 0)
      (hZ : ∀ ξ t, D.slice ξ t ∈ (FactorizationScheme.ofSqZeroKernel
        (fun i j _ _ => if i = 0 ∧ j = 1 then 1 else 0) hK hK2).domain),
      ∀ β ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ μ2,
        (∀ f, D.val f μ2 (β, ξ, t) = 1) ∧
        (DiffractivePartonDistributions.ofFinalStates D _ hZ).val 0 β μ2 ξ t = 1 - Real.log β := by
  refine ⟨modelP, modelN, _, modelMomentum, modelSelection, _, modelVersion,
    fun i j _ => integrableOn_const (by simp), fun i j k _ => ?_, fun ξ t => ?_,
    fun β hβ ξ hξ t ht μ2 => ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [funext_iff]
    · simp [funext_iff, hj]
  · rw [FactorizationScheme.domain_ofSqZeroKernel]
    exact modelVersion_slice_mem ξ t
  · have hmem : (β, ξ, t) ∈ modelBox := ⟨hβ, hξ, ht⟩
    have hval : ∀ f, modelVersion.val f μ2 (β, ξ, t) = 1 := fun f => by
      rw [← DiffractiveDensityVersion.slice_apply, modelVersion_slice_apply, indicator_of_mem hmem,
        Pi.one_apply]
    refine ⟨hval, ?_⟩
    rw [DiffractivePartonDistributions.val_ofFinalStates,
      FactorizationScheme.transform_ofSqZeroKernel, Fin.sum_univ_two]
    have h := convolve_one_modelVersion hβ hξ ht 1 μ2
    simp only [zero_ne_one, and_false, ite_false, and_self, ite_true] at h ⊢
    rw [h, DiffractiveDensityVersion.slice_apply, hval, ← Pi.zero_def,
      CoefficientFunctional.ofRegular_zero, CoefficientFunctional.convolve_zero]
    ring

end EpsilonEridani.Particles.Parton.Diffractive
