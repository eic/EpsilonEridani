/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.MassRapidity
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions

/-!
# Two-photon luminosity with optical-limit survival

The optical-limit hadronic survival probability gives strictly positive luminosity for charged
sources at positive coupling and energies. Exchanging the beams, radial cuts and density
profiles exchanges the energies, or equivalently reverses the rapidity at fixed invariant mass.

For positive photon energies, radial cuts and Lorentz factors, the energy-weighted luminosity
deficit is bounded uniformly for survival probabilities with an integrable deficit. The proof
uses TauCeti's radial tail integrability and integral through the planar `Space` API and Mathlib's
measure-preserving shears. For the black-disk weight the bound uses the area of the independent,
nonnegative separation cut.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ}

private theorem integrable_and_integral_prod_mul_comp
    {f g : Space 2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    {T : Space 2 × Space 2 ≃ᵐ Space 2 × Space 2}
    (hT : MeasurePreserving T (volume.prod volume) (volume.prod volume)) :
    Integrable (fun b ↦ f (T b).1 * g (T b).2) ∧
      (∫ b, f (T b).1 * g (T b).2) = (∫ x, f x) * (∫ x, g x) := by
  rw [Measure.volume_eq_prod]
  exact ⟨hT.integrable_comp_of_integrable (hf.mul_prod hg),
    (hT.integral_comp' (fun b ↦ f b.1 * g b.2)).trans (integral_prod_mul _ _)⟩

private theorem mul_twoPhotonLuminosity_one_sub_le_at_unit_coupling
    {P : Space 2 → ℝ} (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP₀ : ∀ᵐ b, 0 ≤ P b) (hP₁ : ∀ᵐ b, P b ≤ 1) (hP : Integrable (1 - P)) :
    k₁ * k₂ * twoPhotonLuminosity s t 1 R₁ R₂ (1 - P) k₁ k₂ ≤
      (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2) *
        ((∫ b, (1 - P) b) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  let f (R : ℝ) := ((closedBall (0 : Space 2) R)ᶜ).indicator (fun b ↦ (‖b‖ ^ 4)⁻¹)
  let g := 1 - P
  let U := {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}
  let C := (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg₀ : ∀ᵐ b, 0 ≤ g b := hP₁.mono fun b hb ↦ sub_nonneg.mpr hb
  have hg₁ : ∀ᵐ b, |g b| ≤ 1 := by
    filter_upwards [hg₀, hP₀] with b hb hPb
    rw [abs_of_nonneg hb]
    exact sub_le_self _ hPb
  have hf (R : ℝ) (hR : 0 < R) : Integrable (f R) :=
    (Space.integrableOn_inv_norm_pow_four_compl_closedBall hR).integrable_indicator
      isClosed_closedBall.measurableSet.compl
  have hfInt (R : ℝ) (hR : 0 < R) : ∫ b, f R b = π / R ^ 2 := by
    dsimp only [f]
    rw [integral_indicator isClosed_closedBall.measurableSet.compl,
      Space.integral_inv_norm_pow_four_compl_closedBall hR]
  have hL : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact 1 ‖b.1‖ k₁ * t.photonFluxImpact 1 ‖b.2‖ k₂ * g (b.1 - b.2)) U :=
    integrableOn_twoPhotonLuminosity_integrand hs ht hR₁ hR₂ hk₁ hk₂ hP.aestronglyMeasurable hg₁
  -- Reflect the first weight to keep the displacement b₁ - b₂ in both kernels.
  have hgNeg : Integrable (fun x ↦ g (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hP
  let F₁ := fun b : Space 2 × Space 2 ↦ f R₁ b.1 * g (b.1 - b.2)
  let F₂ := fun b : Space 2 × Space 2 ↦ f R₂ b.2 * g (b.1 - b.2)
  have h₁ : MeasurePreserving (MeasurableEquiv.shearSubRight (Space 2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_prod_sub volume volume
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodComm.trans (MeasurableEquiv.shearSubRight (Space 2)))
      (volume.prod volume) (volume.prod volume) := measurePreserving_prod_sub_swap volume volume
  have hfst (b : Space 2 × Space 2) :
      (MeasurableEquiv.shearSubRight (Space 2) b).1 = b.1 := rfl
  have hswap (b : Space 2 × Space 2) :
      (MeasurableEquiv.prodComm.trans (MeasurableEquiv.shearSubRight (Space 2))) b =
        (b.2, b.1 - b.2) := rfl
  have hreflect (b : Space 2 × Space 2) :
      -(MeasurableEquiv.shearSubRight (Space 2) b).2 = b.1 - b.2 :=
    neg_sub b.2 b.1
  obtain ⟨hF₁, hF₁Int⟩ : Integrable F₁ ∧ (∫ b, F₁ b) = (π / R₁ ^ 2) * (∫ x, g x) := by
    simpa only [F₁, hfst, hreflect, hfInt R₁ hR₁, integral_neg_eq_self] using
      integrable_and_integral_prod_mul_comp (hf R₁ hR₁) hgNeg h₁
  obtain ⟨hF₂, hF₂Int⟩ : Integrable F₂ ∧ (∫ b, F₂ b) = (π / R₂ ^ 2) * (∫ x, g x) := by
    simpa only [F₂, hswap, hfInt R₂ hR₂] using
      integrable_and_integral_prod_mul_comp (hf R₂ hR₂) (show Integrable g from hP) h₂
  have hgSep : ∀ᵐ b : Space 2 × Space 2, 0 ≤ g (b.1 - b.2) :=
    (quasiMeasurePreserving_sub volume volume).ae hg₀
  have hmajor := (hF₁.add hF₂).const_mul (C / 2)
  rw [twoPhotonLuminosity_def, ← integral_const_mul]
  calc
    _ ≤ ∫ b in U, C / 2 * (F₁ b + F₂ b) := by
      refine integral_mono_ae (hL.const_mul _) hmajor.integrableOn ?_
      filter_upwards [ae_restrict_mem (s := U)
        ((isOpen_lt continuous_const continuous_norm).measurableSet.prod
          (isOpen_lt continuous_const continuous_norm).measurableSet),
        ae_restrict_of_ae hgSep] with b hb hgb
      obtain ⟨hb₁, hb₂⟩ := Set.mem_prod.mp hb
      have hfOn (R : ℝ) (x : Space 2) (hx : R < ‖x‖) : f R x = (‖x‖ ^ 4)⁻¹ :=
        indicator_of_mem (by simpa using hx) _
      change k₁ * k₂ * (_ * _ * g (b.1 - b.2)) ≤ _
      simp only [F₁, F₂, hfOn R₁ b.1 hb₁, hfOn R₂ b.2 hb₂]
      simp only [← add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hgb
      calc
        _ = (k₁ * s.photonFluxImpact 1 ‖b.1‖ k₁) *
            (k₂ * t.photonFluxImpact 1 ‖b.2‖ k₂) := by ring
        _ ≤ (s.charge ^ 2 * 1 / π ^ 2 / ‖b.1‖ ^ 2) *
            (t.charge ^ 2 * 1 / π ^ 2 / ‖b.2‖ ^ 2) :=
          mul_le_mul (mul_photonFluxImpact_le_div_sq zero_le_one)
            (mul_photonFluxImpact_le_div_sq zero_le_one)
            (mul_nonneg hk₂.le (photonFluxImpact_nonneg zero_le_one hk₂.le)) (by positivity)
        _ = C * ((‖b.1‖ ^ 2)⁻¹ * (‖b.2‖ ^ 2)⁻¹) := by dsimp [C]; ring
        _ ≤ _ := by
          have hsq := two_mul_le_add_sq ((‖b.1‖ ^ 2)⁻¹) ((‖b.2‖ ^ 2)⁻¹)
          simp only [inv_pow, ← pow_mul] at hsq
          convert mul_le_mul_of_nonneg_left hsq (div_nonneg hC two_pos.le) using 1
          ring
    _ ≤ ∫ b : Space 2 × Space 2, C / 2 * (F₁ b + F₂ b) := by
      refine setIntegral_le_integral hmajor (hgSep.mono fun b hgb ↦ ?_)
      have hf₀ (R : ℝ) (x : Space 2) : 0 ≤ f R x :=
        indicator_nonneg (fun _ _ ↦ by positivity) _
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (hf₀ _ _) hgb) (mul_nonneg (hf₀ _ _) hgb))
    _ = _ := by rw [integral_const_mul, integral_add hF₁ hF₂, hF₁Int, hF₂Int]; ring

/-- After multiplying by the photon energies, the luminosity removed by a survival probability
with integrable deficit is bounded uniformly in both energies. The bound depends on the
integrated separation deficit and the two inverse squared radial cuts. -/
theorem mul_photonFlux_mul_sub_twoPhotonLuminosity_le {P : Space 2 → ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP₀ : ∀ᵐ b, 0 ≤ P b) (hP₁ : ∀ᵐ b, P b ≤ 1) (hP : Integrable (1 - P)) :
    k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂) ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        ((∫ b, (1 - P) b) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  have hm : AEStronglyMeasurable P := by
    have hOne : AEStronglyMeasurable (1 : Space 2 → ℝ) := aestronglyMeasurable_const
    simpa only [sub_sub_cancel] using hOne.sub hP.aestronglyMeasurable
  have hb : ∀ᵐ b, |P b| ≤ 1 := by
    filter_upwards [hP₀, hP₁] with b hb₀ hb₁
    exact (abs_of_nonneg hb₀).trans_le hb₁
  rw [photonFlux_mul_sub_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂
    (integrableOn_twoPhotonLuminosity_integrand hs ht hR₁ hR₂ hk₁ hk₂ hm hb),
    twoPhotonLuminosity_eq_sq_mul]
  convert mul_le_mul_of_nonneg_left
    (mul_twoPhotonLuminosity_one_sub_le_at_unit_coupling hs ht hR₁ hR₂ hk₁ hk₂ hP₀ hP₁ hP)
    (sq_nonneg α) using 1 <;> ring

/-- After multiplying by the photon energies, the luminosity removed by the black-disk cut
is bounded uniformly in both energies by the disc area and inverse squared radial cuts. -/
theorem mul_photonFlux_mul_sub_twoPhotonLuminosity_blackDiskSurvival_le {D : ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hD : 0 ≤ D) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ (blackDiskSurvival D) k₁ k₂) ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        (π * D ^ 2 * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  rw [← integral_one_sub_blackDiskSurvival hD]
  exact mul_photonFlux_mul_sub_twoPhotonLuminosity_le hs ht hR₁ hR₂ hk₁ hk₂
    (Filter.Eventually.of_forall fun _ ↦ blackDiskSurvival_nonneg)
    (Filter.Eventually.of_forall fun _ ↦ blackDiskSurvival_le_one)
    (integrable_one_sub_blackDiskSurvival D)

open Particles.Nuclei in
/-- The luminosity weighted by the optical-limit hadronic survival probability is strictly
positive for charged sources, positive coupling and positive photon energies. -/
theorem twoPhotonLuminosity_survivalFactor_pos {nucA nucB : Nucleus} {σNN : ℝ}
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB)
    (hσ : 0 ≤ σNN) (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hZ₁ : s.charge ≠ 0) (hZ₂ : t.charge ≠ 0) (hα : 0 < α)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_pos_iff hs ht hZ₁ hZ₂ hα hR₁ hR₂ hk₁ hk₂
    (aestronglyMeasurable_survivalFactor ρA ρB)
    (Filter.Eventually.of_forall fun b ↦ (survivalFactor_pos ρA ρB b).le)
    (Filter.Eventually.of_forall (survivalFactor_le_one ρA ρB hσ))]
  simp only [survivalFactor_pos ρA ρB, ofPred_true, univ_inter]
  obtain ⟨b₁, hb₁⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₁
  obtain ⟨b₂, hb₂⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₂
  exact ((isOpen_lt continuous_const continuous_norm).prod
    (isOpen_lt continuous_const continuous_norm)).measure_pos volume ⟨(b₁, b₂), hb₁, hb₂⟩

open Particles.Nuclei in
/-- The optical-limit luminosity is invariant under swapping the beams, their radial cuts and
their photon energies together. For identical sources and densities with equal radial cuts,
this gives symmetry in the two energies. -/
theorem twoPhotonLuminosity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) :
    twoPhotonLuminosity t s α R₂ R₁ (survivalFactor σNN ρB ρA) k₂ k₁ =
      twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_swap]
  simp only [survivalFactor_swap_neg]

open Particles.Nuclei in
/-- Swapping the beams, radial cuts and density profiles and negating rapidity preserves
the optical-limit luminosity. -/
theorem twoPhotonLuminosityMassRapidity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) (W y : ℝ) :
    twoPhotonLuminosityMassRapidity t s α R₂ R₁ (survivalFactor σNN ρB ρA) (W, -y) =
      twoPhotonLuminosityMassRapidity s t α R₁ R₂ (survivalFactor σNN ρA ρB) (W, y) := by
  rw [twoPhotonLuminosityMassRapidity_swap]
  simp only [survivalFactor_swap_neg]

end EpsilonEridani.QFT.Scattering.Photoproduction
