/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.MassRapidity
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Small-mass two-photon luminosity with a sharp separation cut

The black-disk survival factor excludes a disc in the relative displacement of the two sources.
The excluded part of the luminosity, multiplied by the product of the photon energies, is
bounded uniformly in both energies. The inverse-square bound on each energy-weighted flux gives
this estimate by integrating the squared radial kernels outside their respective cuts.

Consequently, at fixed rapidity the leading double logarithm of the mass–rapidity luminosity is
the product of the two single-source logarithms, with the photon-pair Jacobian included. For
charges `Z₁, Z₂` the coefficient of `(log W)² / W` is `8 Z₁² Z₂² α² / π²`.

The transverse geometry follows Eq. (9) of Shao and d'Enterria, *gamma-UPC*, JHEP **09** (2022)
248. The point-source spectrum follows Bertulani and Baur, Phys. Rep. **163** (1988) 299.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set Topology

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics
open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

variable {s t : ChargedSource} {α R₁ R₂ D k₁ k₂ : ℝ}

private theorem integrable_and_integral_inverseFourth_outside_disc {R : ℝ} (hR : 0 < R) :
    let f := ((closedBall (0 : Space 2) R)ᶜ).indicator (fun b ↦ (‖b‖ ^ 4)⁻¹)
    Integrable f ∧ (∫ b, f b) = π / R ^ 2 := by
  have hdim : (-4 : ℝ) < -(Module.finrank ℝ (Space 2) : ℝ) := by
    norm_num [Space.finrank_eq_dim]
  have hball : MeasurableSet ((closedBall (0 : Space 2) R)ᶜ) :=
    isClosed_closedBall.measurableSet.compl
  dsimp only
  constructor
  · rw [integrable_indicator_iff hball]
    simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).2 hdim
  · rw [integral_indicator hball]
    simp_rw [← Real.rpow_ofNat, ← Real.rpow_neg (norm_nonneg _)]
    rw [TauCeti.integral_norm_rpow_compl_closedBall (mu := volume) hdim hR]
    norm_num [Space.finrank_eq_dim, Space.volume_metricBall_two_real, Real.rpow_neg hR.le]
    ring

private theorem blackDisk_deficit_bound (hα : 0 ≤ α) (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hD : 0 ≤ D) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₁ * k₂ * twoPhotonLuminosity s t α R₁ R₂ (1 - blackDiskSurvival D) k₁ k₂ ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        (π * D ^ 2 * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  let f (R : ℝ) := ((closedBall (0 : Space 2) R)ᶜ).indicator (fun b ↦ (‖b‖ ^ 4)⁻¹)
  let g := (closedBall (0 : Space 2) D).indicator (1 : Space 2 → ℝ)
  let U := {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}
  let C := (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : Integrable g := integrable_indicator_iff isClosed_closedBall.measurableSet |>.2
    (integrableOn_const (measure_closedBall_lt_top.ne))
  have hgInt : ∫ b, g b = π * D ^ 2 := by
    simp only [g, integral_indicator_one isClosed_closedBall.measurableSet,
      Space.volume_real_closedBall_two _ hD]
  obtain ⟨hf₁, hf₁Int⟩ := integrable_and_integral_inverseFourth_outside_disc hR₁
  obtain ⟨hf₂, hf₂Int⟩ := integrable_and_integral_inverseFourth_outside_disc hR₂
  have hL : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ *
        (1 - blackDiskSurvival D (b.1 - b.2))) U := by
    exact integrableOn_twoPhotonLuminosity_integrand hs ht hR₁ hR₂ hk₁ hk₂
      (aestronglyMeasurable_const.sub (measurable_blackDiskSurvival D).aestronglyMeasurable)
      (C := 1) (Eventually.of_forall fun b ↦ by
        simp only [Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr blackDiskSurvival_le_one)]
        linarith [blackDiskSurvival_nonneg (R := D) (bSep := b)])
  have h₁ := measurePreserving_prod_sub (volume : Measure (Space 2)) volume
  have h₂ := measurePreserving_prod_sub_swap (volume : Measure (Space 2)) volume
  -- Each squared radial kernel separates from the excluded disc after a shear.
  let F₁ := fun b : Space 2 × Space 2 ↦ f R₁ b.1 * g (b.2 - b.1)
  let F₂ := fun b : Space 2 × Space 2 ↦ f R₂ b.2 * g (b.1 - b.2)
  have hF₁ : Integrable F₁ := by
    rw [Measure.volume_eq_prod]
    exact h₁.integrable_comp_of_integrable (hf₁.mul_prod hg)
  have hF₂ : Integrable F₂ := by
    rw [Measure.volume_eq_prod]
    exact h₂.integrable_comp_of_integrable (hf₂.mul_prod hg)
  have hF (R : ℝ) (hf : Integrable (f R))
      {T : Space 2 × Space 2 → Space 2 × Space 2}
      (hT : MeasurePreserving T (volume.prod volume) (volume.prod volume)) :
      ∫ b : Space 2 × Space 2, f R (T b).1 * g (T b).2 = (∫ b, f R b) * (π * D ^ 2) := by
    have hm : AEStronglyMeasurable (fun b ↦ f R b.1 * g b.2)
        (Measure.map T (volume.prod volume)) := by
      rw [hT.map_eq]
      exact (hf.mul_prod hg).aestronglyMeasurable
    rw [Measure.volume_eq_prod, ← integral_map hT.measurable.aemeasurable hm, hT.map_eq,
      integral_prod_mul, hgInt]
  have hf₁' : ∫ b, F₁ b = (π / R₁ ^ 2) * (π * D ^ 2) :=
    (hF R₁ hf₁ h₁).trans (by rw [hf₁Int])
  have hf₂' : ∫ b, F₂ b = (π / R₂ ^ 2) * (π * D ^ 2) :=
    (hF R₂ hf₂ h₂).trans (by rw [hf₂Int])
  -- On the excluded disc, bound the product of the two kernels by their mean square.
  rw [twoPhotonLuminosity_def, ← integral_const_mul]
  calc
    _ ≤ ∫ b in U, C / 2 * (F₁ b + F₂ b) := by
      refine setIntegral_mono_on (hL.const_mul _) (((hF₁.add hF₂).const_mul _).integrableOn)
        ((isOpen_lt continuous_const continuous_norm).measurableSet.prod
          (isOpen_lt continuous_const continuous_norm).measurableSet) ?_
      intro b hb
      obtain ⟨hb₁, hb₂⟩ : R₁ < ‖b.1‖ ∧ R₂ < ‖b.2‖ := hb
      have hb₁' := hR₁.trans hb₁
      have hb₂' := hR₂.trans hb₂
      rcases le_or_gt ‖b.1 - b.2‖ D with h | h
      · have h' : ‖b.2 - b.1‖ ≤ D := by rwa [norm_sub_rev]
        simp only [Pi.sub_apply, Pi.one_apply, blackDiskSurvival_of_le h, sub_zero, mul_one]
        calc
          _ = (k₁ * s.photonFluxImpact α ‖b.1‖ k₁) *
              (k₂ * t.photonFluxImpact α ‖b.2‖ k₂) := by ring
          _ ≤ (s.charge ^ 2 * α / π ^ 2 / ‖b.1‖ ^ 2) *
              (t.charge ^ 2 * α / π ^ 2 / ‖b.2‖ ^ 2) :=
            mul_le_mul (mul_photonFluxImpact_le_div_sq hα hs hb₁' hk₁)
              (mul_photonFluxImpact_le_div_sq hα ht hb₂' hk₂)
              (mul_nonneg hk₂.le (photonFluxImpact_nonneg hα hk₂.le)) (by positivity)
          _ = C * ((‖b.1‖ ^ 2)⁻¹ * (‖b.2‖ ^ 2)⁻¹) := by dsimp [C]; ring
          _ ≤ _ := by
            have hsq := two_mul_le_add_sq ((‖b.1‖ ^ 2)⁻¹) ((‖b.2‖ ^ 2)⁻¹)
            simp only [inv_pow, ← pow_mul] at hsq
            have hmean : C * ((‖b.1‖ ^ 2)⁻¹ * (‖b.2‖ ^ 2)⁻¹) ≤
                C / 2 * ((‖b.1‖ ^ 4)⁻¹ + (‖b.2‖ ^ 4)⁻¹) := by
              convert mul_le_mul_of_nonneg_left hsq (div_nonneg hC two_pos.le) using 1
              ring
            simpa [F₁, F₂, f, g, hb₁, hb₂, h, h'] using hmean
      · simp [F₁, F₂, g, norm_sub_rev (a := b.2), h.not_ge,
          blackDiskSurvival_of_lt h]
    _ ≤ ∫ b : Space 2 × Space 2, C / 2 * (F₁ b + F₂ b) := by
      refine setIntegral_le_integral ((hF₁.add hF₂).const_mul _) (ae_of_all _ fun b ↦ ?_)
      have hf₀ (R : ℝ) (x : Space 2) : 0 ≤ f R x :=
        indicator_nonneg (fun _ _ ↦ by positivity) _
      have hg₀ (x : Space 2) : 0 ≤ g x := indicator_nonneg (fun _ _ ↦ zero_le_one) _
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (hf₀ _ _) (hg₀ _)) (mul_nonneg (hf₀ _ _) (hg₀ _)))
    _ = _ := by rw [integral_const_mul, integral_add hF₁ hF₂, hf₁', hf₂']; ring

/-- After multiplying by the two photon energies, the luminosity removed by the black-disk
cut is bounded uniformly in both energies. The bound depends on the disc area and the two
inverse squared radial cuts. -/
theorem mul_photonFlux_mul_sub_twoPhotonLuminosity_blackDiskSurvival_le
    (hα : 0 ≤ α) (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hD : 0 ≤ D) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₁ * k₂ * (s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
      twoPhotonLuminosity s t α R₁ R₂ (blackDiskSurvival D) k₁ k₂) ≤
      (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
        (π * D ^ 2 * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2) := by
  rw [photonFlux_mul_sub_twoPhotonLuminosity hs ht hR₁ hR₂ hk₁ hk₂
    (integrableOn_twoPhotonLuminosity_integrand hs ht hR₁ hR₂ hk₁ hk₂
      (measurable_blackDiskSurvival D).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ (abs_of_nonneg blackDiskSurvival_nonneg).trans_le
        blackDiskSurvival_le_one))]
  exact blackDisk_deficit_bound hα hs ht hR₁ hR₂ hD hk₁ hk₂

private theorem tendsto_mul_photonFlux_div_neg_log (hγ : 0 < s.gamma) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) :
    Tendsto (fun W ↦ c * W * s.photonFlux α R (c * W) / (-log W)) (𝓝[>] 0)
      (𝓝 (2 * s.charge ^ 2 * α / π)) := by
  let l := 𝓝[>] (0 : ℝ)
  let C := 2 * s.charge ^ 2 * α / π
  have hscale : Tendsto (c * ·) l l :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero hc).ge
  have hlog : (fun W ↦ log (s.gamma / (c * W * R))) ~[l] fun W ↦ -log W := by
    have hcst : (fun _ : ℝ ↦ log (s.gamma / (c * R))) =o[l] fun W ↦ -log W :=
      isLittleO_const_left.2 (Or.inr (tendsto_abs_atTop_atTop.comp tendsto_neg_log_nhdsGT_zero))
    refine ((IsEquivalent.refl (u := fun W : ℝ ↦ -log W)).add_isLittleO hcst).congr_left ?_
    filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
    simp only [Pi.add_apply, log_div hγ.ne' (by positivity : c * W * R ≠ 0),
      log_div hγ.ne' (by positivity : c * R ≠ 0),
      log_mul (mul_ne_zero hc.ne' hW.ne') hR.ne', log_mul hc.ne' hW.ne', log_mul hc.ne' hR.ne']
    ring
  have hflux := (s.isEquivalent_photonFlux_mul_log_div hγ hR α).comp_tendsto hscale
  have h : (fun W ↦ c * W * s.photonFlux α R (c * W)) ~[l] fun W ↦ C * (-log W) := by
    refine (((IsEquivalent.refl (u := fun W : ℝ ↦ c * W)).mul hflux).congr_right
      ?_).trans ((IsEquivalent.refl (u := fun _ : ℝ ↦ C)).mul hlog)
    filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
    simp only [Pi.mul_apply, Function.comp_apply, C]
    field_simp
  have hq : (fun W ↦ c * W * s.photonFlux α R (c * W) / (-log W)) ~[l] fun _ ↦ C := by
    refine (h.div (IsEquivalent.refl (u := fun W : ℝ ↦ -log W))).congr_right ?_
    have hlt : ∀ᶠ W : ℝ in l, W < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlt, self_mem_nhdsWithin] with W hW₁ (hW : 0 < W)
    simp only [Pi.div_apply]
    rw [mul_div_cancel_right₀ _ (neg_ne_zero.mpr (log_neg hW hW₁).ne)]
  exact hq.symm.tendsto_nhds tendsto_const_nhds

/-- At every fixed rapidity the black-disk mass–rapidity luminosity has leading term
`(8 Z₁² Z₂² α² / π²) (log W)² / W` as the invariant mass `W` tends to zero from above.
The scaled limit also applies to neutral sources, for which the coefficient is zero. -/
theorem tendsto_mul_twoPhotonLuminosityMassRapidity_blackDiskSurvival_div_log_sq
    (hα : 0 ≤ α) (hs : 0 < s.gamma) (ht : 0 < t.gamma) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hD : 0 ≤ D) (y : ℝ) :
    Tendsto (fun W ↦ W * twoPhotonLuminosityMassRapidity s t α R₁ R₂
      (blackDiskSurvival D) (W, y) / (log W) ^ 2) (𝓝[>] 0)
      (𝓝 (8 * s.charge ^ 2 * t.charge ^ 2 * α ^ 2 / π ^ 2)) := by
  let energy₁ := fun W ↦ (photonPairEnergies (W, y)).1
  let energy₂ := fun W ↦ (photonPairEnergies (W, y)).2
  let F := fun W ↦ s.photonFlux α R₁ (energy₁ W) * t.photonFlux α R₂ (energy₂ W)
  let L := fun W ↦
    twoPhotonLuminosity s t α R₁ R₂ (blackDiskSurvival D) (energy₁ W) (energy₂ W)
  let C := (s.charge ^ 2 * α / π ^ 2) * (t.charge ^ 2 * α / π ^ 2) *
    (π * D ^ 2 * (π / R₁ ^ 2 + π / R₂ ^ 2) / 2)
  have hprod : Tendsto (fun W ↦ energy₁ W * energy₂ W * F W / (log W) ^ 2) (𝓝[>] 0)
      (𝓝 ((2 * s.charge ^ 2 * α / π) * (2 * t.charge ^ 2 * α / π))) := by
    refine ((tendsto_mul_photonFlux_div_neg_log (α := α) hs hR₁
      (div_pos (exp_pos y) two_pos)).mul
      (tendsto_mul_photonFlux_div_neg_log (α := α) ht hR₂
        (div_pos (exp_pos (-y)) two_pos))).congr ?_
    intro W
    have henergy (x : ℝ) : W / 2 * exp x = exp x / 2 * W := by ring
    simp only [F, energy₁, energy₂, photonPairEnergies_def, henergy]
    ring
  have hlog : Tendsto (fun W : ℝ ↦ (log W) ^ 2) (𝓝[>] 0) atTop := by
    simpa only [neg_sq] using tendsto_neg_log_nhdsGT_zero.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)
  have herror : Tendsto (fun W ↦ energy₁ W * energy₂ W * (F W - L W) / (log W) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := C) ?_ ?_ hlog
    · filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
      have hk₁ : 0 < energy₁ W := by simp only [energy₁, photonPairEnergies_def]; positivity
      have hk₂ : 0 < energy₂ W := by simp only [energy₂, photonPairEnergies_def]; positivity
      refine mul_nonneg (mul_nonneg hk₁.le hk₂.le) (sub_nonneg.mpr ?_)
      exact twoPhotonLuminosity_le_photonFlux_mul hs ht hα hR₁ hR₂ hk₁ hk₂
        (Eventually.of_forall fun _ ↦ blackDiskSurvival_nonneg)
        (Eventually.of_forall fun _ ↦ blackDiskSurvival_le_one)
    · filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
      exact mul_photonFlux_mul_sub_twoPhotonLuminosity_blackDiskSurvival_le hα hs ht hR₁ hR₂ hD
        (by simp only [energy₁, photonPairEnergies_def]; positivity)
        (by simp only [energy₂, photonPairEnergies_def]; positivity)
  have h := (hprod.sub herror).const_mul 2
  have hcoef : 2 * ((2 * s.charge ^ 2 * α / π) * (2 * t.charge ^ 2 * α / π)) =
      8 * s.charge ^ 2 * t.charge ^ 2 * α ^ 2 / π ^ 2 := by ring
  rw [sub_zero, hcoef] at h
  refine h.congr fun W ↦ ?_
  have hk : energy₁ W * energy₂ W = W ^ 2 / 4 :=
    (eq_div_iff_mul_eq (by norm_num : (4 : ℝ) ≠ 0)).2 (by
      rw [mul_comm _ 4]
      exact four_mul_photonPairEnergies_fst_mul_snd (W, y))
  rw [twoPhotonLuminosityMassRapidity_def, hk]
  -- The luminosities in the two coordinates differ by the Jacobian `W / 2`.
  simp only [L, energy₁, energy₂]
  ring

end EpsilonEridani.QFT.Scattering.Photoproduction
