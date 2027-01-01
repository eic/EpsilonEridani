/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.MassRapidity
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions
import Mathlib.Analysis.Convolution
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Two-photon luminosity with optical-limit survival

The optical-limit hadronic survival probability gives strictly positive luminosity for charged
sources at positive coupling and energies. Exchanging the beams, radial cuts and density
profiles exchanges the energies, or equivalently reverses the rapidity at fixed invariant mass.

For positive photon energies, radial cuts and Lorentz factors, the energy-weighted luminosity
deficit is bounded in absolute value uniformly for separation weights with integrable deficit.
The proof uses TauCeti's radial tail integrability and integral and Mathlib's product
integrability and integral formula for convolution. For the black-disk weight the bound uses the
area of the independent, nonnegative separation cut.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ}

-- The inverse-square product is bounded by the mean of the two inverse-fourth tails.
private theorem mul_photonFluxImpact_mul_le (hk₂ : 0 ≤ k₂) (r₁ r₂ : ℝ) :
    k₁ * k₂ * (s.photonFluxImpact 1 r₁ k₁ * t.photonFluxImpact 1 r₂ k₂) ≤
      (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2) / 2 *
        ((r₁ ^ 4)⁻¹ + (r₂ ^ 4)⁻¹) := by
  calc
    _ = (k₁ * s.photonFluxImpact 1 r₁ k₁) * (k₂ * t.photonFluxImpact 1 r₂ k₂) := by ring
    _ ≤ (s.charge ^ 2 * 1 / π ^ 2 / r₁ ^ 2) * (t.charge ^ 2 * 1 / π ^ 2 / r₂ ^ 2) :=
      mul_le_mul (mul_photonFluxImpact_le_div_sq zero_le_one)
        (mul_photonFluxImpact_le_div_sq zero_le_one)
        (mul_nonneg hk₂ (photonFluxImpact_nonneg zero_le_one hk₂)) (by positivity)
    _ = (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2) * ((r₁ ^ 2)⁻¹ * (r₂ ^ 2)⁻¹) := by
      ring
    _ ≤ _ := by
      have hsq := two_mul_le_add_sq ((r₁ ^ 2)⁻¹) ((r₂ ^ 2)⁻¹)
      simp only [inv_pow, ← pow_mul] at hsq
      convert mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2) / 2 by positivity)
        using 1
      ring

private theorem integrableOn_and_abs_mul_twoPhotonLuminosity_le_at_unit_coupling
    {g : Space 2 → ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hg : Integrable g) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact 1 ‖b.1‖ k₁ * t.photonFluxImpact 1 ‖b.2‖ k₂ * g (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) ∧
    |k₁ * k₂ * twoPhotonLuminosity s t 1 R₁ R₂ g k₁ k₂| ≤
      (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2) *
        ((∫ b, |g b|) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  let f (R : ℝ) := ((closedBall (0 : Space 2) R)ᶜ).indicator (fun b ↦ (‖b‖ ^ 4)⁻¹)
  let U := {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}
  let C := (s.charge ^ 2 / π ^ 2) * (t.charge ^ 2 / π ^ 2)
  have hdim : (-4 : ℝ) < -(Module.finrank ℝ (Space 2) : ℝ) := by
    norm_num [Space.finrank_eq_dim]
  have hf (R : ℝ) (hR : 0 < R) : Integrable (f R) := by
    apply IntegrableOn.integrable_indicator _ isClosed_closedBall.measurableSet.compl
    simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).2 hdim
  have hfInt (R : ℝ) (hR : 0 < R) : ∫ b, f R b = π / R ^ 2 := by
    dsimp only [f]
    rw [integral_indicator isClosed_closedBall.measurableSet.compl]
    simp_rw [← Real.rpow_ofNat, ← Real.rpow_neg (norm_nonneg _)]
    rw [TauCeti.integral_norm_rpow_compl_closedBall (mu := volume) hdim hR]
    norm_num [Space.finrank_eq_dim, Space.volume_metricBall_two_real, Real.rpow_neg hR.le]
    ring
  -- Apply Fubini to the convolution integrand, with the second coordinate as the integration
  -- variable of the convolution.
  have hconv {u v : Space 2 → ℝ} (hu : Integrable u) (hv : Integrable v) :
      Integrable (fun b : Space 2 × Space 2 ↦ u b.2 * v (b.1 - b.2))
        (volume.prod volume) ∧
      (∫ b : Space 2 × Space 2, u b.2 * v (b.1 - b.2) ∂(volume.prod volume)) =
        (∫ x, u x) * (∫ x, v x) := by
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have h := hu.convolution_integrand L hv
    refine ⟨?_, ?_⟩
    · simpa only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
    · simpa only [L, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (integral_prod _ h).trans (integral_convolution L hu hv)
  let F₁ := fun b : Space 2 × Space 2 ↦ f R₁ b.1 * |g (b.1 - b.2)|
  let F₂ := fun b : Space 2 × Space 2 ↦ f R₂ b.2 * |g (b.1 - b.2)|
  -- Reflect the first weight after swapping coordinates to keep the displacement b₁ - b₂.
  have hgNeg : Integrable (fun x ↦ |g (-x)|) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg.abs
  obtain ⟨h₁, h₁Int⟩ := hconv (hf R₁ hR₁) hgNeg
  obtain ⟨h₂, h₂Int⟩ := hconv (hf R₂ hR₂) hg.abs
  have hF₁ : Integrable F₁ := by
    rw [Measure.volume_eq_prod]
    simpa only [F₁, Function.comp_def, Prod.swap, neg_sub] using h₁.swap
  have hF₂ : Integrable F₂ := by simpa only [F₂, Measure.volume_eq_prod] using h₂
  have hF₁Int : ∫ b, F₁ b = (π / R₁ ^ 2) * (∫ x, |g x|) := by
    rw [Measure.volume_eq_prod]
    have hreflect : (∫ x, |g (-x)|) = ∫ x, |g x| :=
      integral_neg_eq_self (fun x ↦ |g x|) volume
    simpa only [F₁, Prod.swap, neg_sub, hfInt R₁ hR₁, hreflect] using
      (integral_prod_swap _).trans h₁Int
  have hF₂Int : ∫ b, F₂ b = (π / R₂ ^ 2) * (∫ x, |g x|) := by
    simpa only [F₂, Measure.volume_eq_prod, hfInt R₂ hR₂] using h₂Int
  let H := fun b : Space 2 × Space 2 ↦
    k₁ * k₂ * (s.photonFluxImpact 1 ‖b.1‖ k₁ * t.photonFluxImpact 1 ‖b.2‖ k₂ * g (b.1 - b.2))
  have hmajor := (hF₁.add hF₂).const_mul (C / 2)
  have hbound : ∀ᵐ b ∂volume.restrict U, |H b| ≤ C / 2 * (F₁ b + F₂ b) := by
    filter_upwards [ae_restrict_mem (s := U)
      ((isOpen_lt continuous_const continuous_norm).measurableSet.prod
        (isOpen_lt continuous_const continuous_norm).measurableSet)] with b hb
    obtain ⟨hb₁, hb₂⟩ := Set.mem_prod.mp hb
    have hfOn (R : ℝ) (x : Space 2) (hx : R < ‖x‖) : f R x = (‖x‖ ^ 4)⁻¹ :=
      indicator_of_mem (by simpa using hx) _
    have hflux : 0 ≤ k₁ * k₂ * (s.photonFluxImpact 1 ‖b.1‖ k₁ *
        t.photonFluxImpact 1 ‖b.2‖ k₂) :=
      mul_nonneg (mul_nonneg hk₁.le hk₂.le)
        (mul_nonneg (photonFluxImpact_nonneg zero_le_one hk₁.le)
          (photonFluxImpact_nonneg zero_le_one hk₂.le))
    simp only [H, F₁, F₂, hfOn R₁ b.1 hb₁, hfOn R₂ b.2 hb₂, ← add_mul]
    rw [← mul_assoc, abs_mul, abs_of_nonneg hflux]
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_photonFluxImpact_mul_le (s := s) (t := t) (k₁ := k₁) hk₂.le ‖b.1‖ ‖b.2‖)
      (abs_nonneg (g (b.1 - b.2)))
  have hm₁ : Measurable fun b : Space 2 × Space 2 ↦ s.photonFluxImpact 1 ‖b.1‖ k₁ :=
    measurable_photonFluxImpact.comp (measurable_fst.norm.prodMk measurable_const)
  have hm₂ : Measurable fun b : Space 2 × Space 2 ↦ t.photonFluxImpact 1 ‖b.2‖ k₂ :=
    measurable_photonFluxImpact.comp (measurable_snd.norm.prodMk measurable_const)
  have hm := hg.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub (volume : Measure (Space 2)) volume)
  have hH : IntegrableOn H U :=
    hmajor.integrableOn.mono' (((hm₁.mul hm₂).aestronglyMeasurable.mul hm).const_mul _).restrict
      (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound)
  constructor
  · have hk : k₁ * k₂ ≠ 0 := (mul_pos hk₁ hk₂).ne'
    simpa only [H, U, IntegrableOn, inv_mul_cancel_left₀ hk] using hH.const_mul (k₁ * k₂)⁻¹
  rw [twoPhotonLuminosity_def, ← integral_const_mul]
  calc
    |∫ b in U, H b| ≤ ∫ b in U, |H b| := abs_integral_le_integral_abs
    _ ≤ ∫ b in U, C / 2 * (F₁ b + F₂ b) :=
      integral_mono_ae hH.abs hmajor.integrableOn hbound
    _ ≤ ∫ b : Space 2 × Space 2, C / 2 * (F₁ b + F₂ b) := by
      refine setIntegral_le_integral hmajor (.of_forall fun b ↦ ?_)
      have hf₀ (R : ℝ) (x : Space 2) : 0 ≤ f R x :=
        indicator_nonneg (fun _ _ ↦ by positivity) _
      exact mul_nonneg (by dsimp [C]; positivity)
        (add_nonneg (mul_nonneg (hf₀ _ _) (abs_nonneg _)) (mul_nonneg (hf₀ _ _) (abs_nonneg _)))
    _ = _ := by rw [integral_const_mul, integral_add hF₁ hF₂, hF₁Int, hF₂Int]; ring

/-- After multiplying by the positive photon energies, the absolute luminosity deficit of a
separation weight is bounded uniformly in both energies by the integral of the absolute
separation deficit, with inverse squared radial cuts and a charge- and coupling-dependent
prefactor. -/
theorem abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le {P : Space 2 → ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hP : Integrable (1 - P)) :
    |k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂)| ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        ((∫ b, |(1 - P) b|) * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  obtain ⟨hdeficit, hbound⟩ :=
    integrableOn_and_abs_mul_twoPhotonLuminosity_le_at_unit_coupling
      (s := s) (t := t) hk₁ hk₂ hR₁ hR₂ hP
  have hone := integrableOn_twoPhotonLuminosity_integrand (s := s) (t := t) (α := 1)
    (P := 1) (C := 1) hs ht hR₁ hR₂ hk₁ hk₂ aestronglyMeasurable_const
    (.of_forall fun _ ↦ by simp)
  have hweighted : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact 1 ‖b.1‖ k₁ * t.photonFluxImpact 1 ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) := by
    convert hone.sub hdeficit using 1
    ext b
    simp only [Pi.sub_apply, ← mul_sub, sub_sub_cancel]
  rw [← twoPhotonLuminosity_one hs ht hR₁ hR₂ hk₁ hk₂,
    twoPhotonLuminosity_eq_sq_mul (P := 1), twoPhotonLuminosity_eq_sq_mul (P := P),
    ← mul_sub, twoPhotonLuminosity_one hs ht hR₁ hR₂ hk₁ hk₂,
    photonFlux_mul_sub_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂ hweighted]
  rw [mul_left_comm (k₁ * k₂), abs_mul, abs_of_nonneg (sq_nonneg α)]
  convert mul_le_mul_of_nonneg_left hbound (sq_nonneg α) using 1
  ring

/-- After multiplying by the photon energies, the luminosity removed by the black-disk cut
is bounded uniformly in both energies. The bound is the disc area times the mean of the
two inverse squared radial cuts and a charge- and coupling-dependent prefactor. -/
theorem mul_photonFlux_mul_sub_twoPhotonLuminosity_blackDiskSurvival_le {D : ℝ}
    (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hD : 0 ≤ D) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ (blackDiskSurvival D) k₁ k₂) ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        (π * D ^ 2 * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  have habs : (fun b ↦ |(1 - blackDiskSurvival D) b|) = (fun b ↦ 1 - blackDiskSurvival D b) := by
    funext b
    exact abs_of_nonneg (sub_nonneg.mpr blackDiskSurvival_le_one)
  have h := abs_mul_photonFlux_mul_sub_twoPhotonLuminosity_le
    (s := s) (t := t) (α := α) hs ht hR₁ hR₂ hk₁ hk₂ (integrable_one_sub_blackDiskSurvival D)
  rw [habs, integral_one_sub_blackDiskSurvival hD] at h
  exact (le_abs_self _).trans h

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
