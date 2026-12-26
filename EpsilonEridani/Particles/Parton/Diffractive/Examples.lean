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
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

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
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory Lorentz.Vector Set PDF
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

/-- A massive momentum with a positive light-cone component is future causal. -/
private theorem causallyFollows_zero_of_pos {n p' : Lorentz.Vector} (hn : causallyFollows 0 n)
    (hsq : ⟪p', p'⟫ₘ = 1) (hpos : 0 < ⟪p', n⟫ₘ) : causallyFollows 0 p' := by
  refine causallyFollows_zero_iff.2 ⟨hsq ▸ zero_le_one, ?_⟩
  by_contra! hneg
  have h : causallyFollows 0 (-p') := causallyFollows_zero_iff.2
    ⟨by simp [hsq], by simpa [timeComponent] using hneg.le⟩
  have := minkowskiProduct_nonneg_of_causallyFollows h hn
  rw [map_neg, _root_.neg_apply] at this
  linarith

/-- **The operator representation admits a non-zero diffractive density.** There are a field with
the translation law, a target, and generalised final states of definite momentum, all selected with
the target recovered at its own mass, whose diffractive spectrum has a Lebesgue density that does
not vanish almost everywhere. -/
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
      diffractiveSpectrum n (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) T ≪ volume ∧
      ¬ diffractiveDensity n (fun ω => quarkMatrixElement ψ (X ω).val u.val 0) T =ᵐ[volume] 0 := by
  set P : Lorentz.Vector := basis (Sum.inl 0) with hPdef
  set n : Lorentz.Vector := (minkowskiAxis (d := 3) 2).nMinus with hndef
  have hPP : ⟪P, P⟫ₘ = 1 := by simp [hPdef]
  have hPn : 0 < ⟪P, n⟫ₘ := by simp [hPdef, hndef, basis_apply]
  have hn : causallyFollows 0 n := causallyFollows_zero_iff.2
    ⟨by simp [hndef], by simp [hndef,
      LinearMap.BilinForm.LightConeBasis.minkowskiAxis_nMinus_eq_smul_sub, basis_apply]⟩
  have hPcausal := causallyFollows_zero_of_pos hn hPP hPn
  have hbox : MeasurableSet modelBox :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hex : ∀ q ∈ modelBox, ∃ p' : Lorentz.Vector, ⟪p', p'⟫ₘ = 1 ∧
      lightConeFractionLost P n p' = q.2.1 ∧ ⟪P - p', P - p'⟫ₘ = q.2.2 :=
    fun q hq => exists_target_momentum hq.2.1 hq.2.2
  choose! p' hsq hfrac ht using hex
  -- The rest of the final state carries the fraction `ξ (1 - β)` of the target momentum.
  let p : ℝ × ℝ × ℝ → Lorentz.Vector := fun q => p' q + (q.2.1 * (1 - q.1)) • P
  have hc : ∀ q ∈ modelBox, 0 ≤ q.2.1 * (1 - q.1) := fun q hq =>
    mul_nonneg hq.2.1.1.le (sub_nonneg.2 hq.1.2.le)
  have htarget : ∀ q ∈ modelBox, IsTargetLike P ⟪P, P⟫ₘ (p' q) (p q) := fun q hq => by
    refine ⟨hPP ▸ one_pos, ?_, ?_, (hPP.trans (hsq q hq).symm).le, ((hsq q hq).trans hPP.symm).le⟩
    · refine causallyFollows_zero_of_pos hn (hsq q hq) ?_
      have h := hfrac q hq
      rw [lightConeFractionLost_def, div_eq_iff hPn.ne', map_sub, sub_apply] at h
      nlinarith [hq.2.1.2]
    · have hr : causallyFollows 0 (p q - p' q) := by
        rw [causallyFollows_zero_iff] at hPcausal ⊢
        simp only [p, add_sub_cancel_left, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg (hc q hq) (mul_nonneg (hc q hq) hPcausal.1),
          mul_nonneg (hc q hq) hPcausal.2⟩
      simpa only [causallyFollows, interiorFutureLightCone, futureLightConeBoundary,
        Set.mem_ofPred_eq, sub_zero] using hr
  have hvars : ∀ q ∈ modelBox, diffractiveVariables P n (p' q) (p q) = q := fun q hq => by
    have hx : lightConeFractionLost P n (p q) = q.2.1 * q.1 := by
      have h := hfrac q hq
      rw [lightConeFractionLost_def, div_eq_iff hPn.ne'] at h ⊢
      simp only [p, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
        at h ⊢
      linear_combination h
    rw [diffractiveVariables_def, hx, hfrac q hq, ht q hq, mul_div_cancel_left₀ _ hq.2.1.1.ne']
  let T : TargetSelection P ⟪P, P⟫ₘ (volume.restrict modelBox) p :=
    { states := univ
      momentum := p'
      measurableSet_states := MeasurableSet.univ
      momentum_of_notMem := fun ω hω => (hω (mem_univ ω)).elim
      isTargetLike := (ae_restrict_mem hbox).mono fun q hq _ => htarget q hq }
  have hae : (fun q => diffractiveVariables P n (p' q) (p q)) =ᵐ[volume.restrict modelBox] id :=
    (ae_restrict_mem hbox).mono hvars
  have hmeas : AEMeasurable (fun q => diffractiveVariables P n (p' q) (p q))
      (volume.restrict modelBox) := aemeasurable_id.congr hae.symm
  -- All final states have the amplitude `1`, so the spectrum is the Lebesgue measure on the box.
  have hspec : diffractiveSpectrum n (fun q => quarkMatrixElement (modelField P)
      (modelFinalState (p q)).val (modelTarget P).val 0) T = volume.restrict modelBox := by
    have hamp : ∀ q, ‖quarkMatrixElement (modelField P) (modelFinalState (p q)).val
        (modelTarget P).val 0‖ₑ = 1 := fun q => by
      rw [← ofReal_norm, EuclideanSpace.norm_eq]
      simp [modelFinalState, modelField_apply, modelTarget_apply_self]
    rw [diffractiveSpectrum_def, finalStateMeasure_def]
    simp only [hamp, one_pow, T, Measure.restrict_univ]
    rw [← Pi.one_def, withDensity_one, Measure.map_congr hae, Measure.map_id]
  have hsub : modelBox ⊆ diffractiveRegion := fun q hq => mem_diffractiveRegion_iff.2
    ⟨Ioo_subset_Ioc_self hq.1, ⟨hq.2.1.1, by linarith [hq.2.1.2]⟩, by linarith [hq.2.2.2]⟩
  have hrestrict : (volume.restrict modelBox).restrict diffractiveRegion =
      volume.restrict modelBox := by
    rw [Measure.restrict_restrict measurableSet_diffractiveRegion, inter_eq_right.2 hsub]
  refine ⟨_, inferInstance, inferInstance, modelTranslation, P, n, modelField P, modelTarget P,
    volume.restrict modelBox, p, fun q => modelFinalState (p q), T, hn, hPn,
    modelField_covariant P, rfl, hmeas,
    hspec.le.absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous,
    fun hzero => ?_⟩
  have : SigmaFinite ((diffractiveSpectrum n (fun q => quarkMatrixElement (modelField P)
      (modelFinalState (p q)).val (modelTarget P).val 0) T).restrict diffractiveRegion) := by
    rw [hspec]
    infer_instance
  have hdens := withDensity_diffractiveDensity n (fun q => quarkMatrixElement (modelField P)
    (modelFinalState (p q)).val (modelTarget P).val 0) T (by
      rw [hspec]
      exact Measure.absolutelyContinuous_of_le (Measure.restrict_le_self.trans
        Measure.restrict_le_self))
  rw [hspec, hrestrict, withDensity_congr_ae (g := 0) (by
    filter_upwards [hzero] with q hq
    rw [hq]
    simp), withDensity_zero, eq_comm, Measure.restrict_eq_zero] at hdens
  have hopen : IsOpen modelBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  exact (hopen.measure_pos volume ⟨(1 / 2, 1 / 4, -3 / 2), by norm_num [modelBox]⟩).ne' hdens

end EpsilonEridani.Particles.Parton.Diffractive
