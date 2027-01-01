/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.ImpactParameter
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-photon luminosity with hadronic survival

For two equivalent photons fusing at a common transverse point, let `b₁` and `b₂` be the
displacements from the respective source centres to that point. The no-hadronic-interaction
probability is evaluated at `b₁ - b₂`, the centre of source 2 relative to source 1.
The two point-source fluxes
have separate lower radial cuts, since each is singular at its own source centre.

`twoPhotonLuminosity` gives the luminosity per unit of each photon energy. Removing the
survival weight gives the product of the integrated point-source fluxes. The difference
is precisely the luminosity weighted by the probability of an inelastic interaction.

## References

* H.-S. Shao and D. d'Enterria, *gamma-UPC*, JHEP **09** (2022) 248,
  equations (8)–(9), [arXiv:2207.03012](https://arxiv.org/abs/2207.03012).
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)
open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

/-- The two-photon luminosity `d²L/(dk₁ dk₂)` with a separation weight `P`.
The cut `Rᵢ` applies to the distance from source `i` to the fusion point. The weight `P` is
evaluated at the centre of source 2 relative to source 1, `b₁ - b₂`. -/
def twoPhotonLuminosity (s t : ChargedSource) (α R₁ R₂ : ℝ) (P : Space 2 → ℝ)
    (k₁ k₂ : ℝ) : ℝ :=
  ∫ b in {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖},
    s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2)

/-- The defining impact-parameter integral for the two-photon luminosity. -/
theorem twoPhotonLuminosity_def (s t : ChargedSource) (α R₁ R₂ : ℝ) (P : Space 2 → ℝ)
    (k₁ k₂ : ℝ) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      ∫ b in {b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖},
        s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2) := (rfl)

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ} {P Q : Space 2 → ℝ}

private theorem fluxImpact_mul_eq_sq_mul (b : Space 2 × Space 2) :
    s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ =
      α ^ 2 * (s.photonFluxImpact 1 ‖b.1‖ k₁ * t.photonFluxImpact 1 ‖b.2‖ k₂) := by
  simp only [photonFluxImpact_def]
  ring

private theorem integrableOn_fluxImpact_mul (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂)
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integrableOn_photonFluxImpact_norm (s := s) hs hR₁ hk₁).mul_prod
    (integrableOn_photonFluxImpact_norm (s := t) ht hR₂ hk₂)

/-- The luminosity integrand is integrable for positive cuts, energies and Lorentz factors,
and any almost everywhere strongly measurable and essentially bounded separation weight. -/
theorem integrableOn_twoPhotonLuminosity_integrand (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : AEStronglyMeasurable P) {C : ℝ} (hC : ∀ᵐ b, |P b| ≤ C) :
    IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}) :=
  (integrableOn_fluxImpact_mul hs ht hR₁ hR₂ hk₁ hk₂).mul_bdd
    (hP.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).restrict
    (ae_restrict_of_ae ((quasiMeasurePreserving_sub volume volume).ae
      (by simpa only [Real.norm_eq_abs] using hC)))

/-- Changing the separation weight on a null set leaves the luminosity unchanged. -/
theorem twoPhotonLuminosity_congr (hPQ : P =ᵐ[volume] Q) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      twoPhotonLuminosity s t α R₁ R₂ Q k₁ k₂ := by
  simp only [twoPhotonLuminosity_def]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    ((quasiMeasurePreserving_sub volume volume).ae_eq_comp hPQ)] with b hb
  simp only [Function.comp_apply] at hb
  rw [hb]

/-- The luminosity of a sum of weights is the sum of their luminosities when both weighted
integrands are integrable. -/
theorem twoPhotonLuminosity_add
    (hP : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}))
    (hQ : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * Q (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖})) :
    twoPhotonLuminosity s t α R₁ R₂ (P + Q) k₁ k₂ =
      twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ + twoPhotonLuminosity s t α R₁ R₂ Q k₁ k₂ := by
  simp only [twoPhotonLuminosity_def, Pi.add_apply, mul_add]
  exact integral_add hP hQ

/-- The luminosity of a difference of weights is the difference of their luminosities when both
weighted integrands are integrable. -/
theorem twoPhotonLuminosity_sub
    (hP : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖}))
    (hQ : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * Q (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖})) :
    twoPhotonLuminosity s t α R₁ R₂ (P - Q) k₁ k₂ =
      twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ - twoPhotonLuminosity s t α R₁ R₂ Q k₁ k₂ := by
  simp only [twoPhotonLuminosity_def, Pi.sub_apply, mul_sub]
  exact integral_sub hP hQ

/-- Multiplying the separation weight by a constant scales the luminosity by that constant. -/
theorem twoPhotonLuminosity_const_mul (c : ℝ) :
    twoPhotonLuminosity s t α R₁ R₂ (fun b ↦ c * P b) k₁ k₂ =
      c * twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ := by
  simpa only [twoPhotonLuminosity_def, mul_left_comm] using
    integral_const_mul c (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))

/-- The two-photon luminosity scales with the square of the coupling. -/
theorem twoPhotonLuminosity_eq_sq_mul :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      α ^ 2 * twoPhotonLuminosity s t 1 R₁ R₂ P k₁ k₂ := by
  rw [← twoPhotonLuminosity_const_mul]
  simp only [twoPhotonLuminosity_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b ↦ by
    simp only [fluxImpact_mul_eq_sq_mul (α := α) b]
    ring

/-- The luminosity with zero separation weight is zero. -/
@[simp]
theorem twoPhotonLuminosity_zero :
    twoPhotonLuminosity s t α R₁ R₂ 0 k₁ k₂ = 0 := by
  simp [twoPhotonLuminosity_def]

/-- The luminosity is jointly measurable in the two photon energies. -/
@[fun_prop]
theorem measurable_twoPhotonLuminosity (hP : AEStronglyMeasurable P) :
    Measurable fun k : ℝ × ℝ ↦ twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 := by
  simp_rw [twoPhotonLuminosity_congr hP.ae_eq_mk, twoPhotonLuminosity_def]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  apply Measurable.stronglyMeasurable
  have hs : Measurable fun p : ℝ × ℝ ↦ s.photonFluxImpact α p.1 p.2 :=
    measurable_photonFluxImpact (s := s)
  have ht : Measurable fun p : ℝ × ℝ ↦ t.photonFluxImpact α p.1 p.2 :=
    measurable_photonFluxImpact (s := t)
  exact ((hs.comp (measurable_snd.fst.norm.prodMk measurable_fst.fst)).mul
    (ht.comp (measurable_snd.snd.norm.prodMk measurable_fst.snd))).mul
    (hP.measurable_mk.comp (measurable_snd.fst.sub measurable_snd.snd))

/-- Exchanging the beams reverses the oriented separation and interchanges the photon energies. -/
theorem twoPhotonLuminosity_swap :
    twoPhotonLuminosity t s α R₂ R₁ Q k₂ k₁ =
      twoPhotonLuminosity s t α R₁ R₂ (fun b ↦ Q (-b)) k₁ k₂ := by
  simp only [twoPhotonLuminosity_def]
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap _ _
    (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * Q (-(b.1 - b.2)))]
  simp only [Prod.swap, neg_sub]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private theorem fluxImpact_mul_nonneg (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (b : Space 2 × Space 2) :
    0 ≤ s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ := by
  rw [fluxImpact_mul_eq_sq_mul]
  exact mul_nonneg (sq_nonneg α)
    (mul_nonneg (photonFluxImpact_nonneg zero_le_one hk₁)
      (photonFluxImpact_nonneg zero_le_one hk₂))

private theorem twoPhotonLuminosity_integrand_nonneg_ae
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hP : ∀ᵐ b, 0 ≤ P b) :
    ∀ᵐ b : Space 2 × Space 2,
      0 ≤ s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2) :=
  ((quasiMeasurePreserving_sub volume volume).ae hP).mono fun b hb ↦
    mul_nonneg (fluxImpact_mul_nonneg hk₁ hk₂ b) hb

/-- An almost everywhere nonnegative separation weight gives a nonnegative luminosity. -/
theorem twoPhotonLuminosity_nonneg (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hP : ∀ᵐ b, 0 ≤ P b) :
    0 ≤ twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ := by
  rw [twoPhotonLuminosity_def]
  exact integral_nonneg_of_ae (ae_restrict_of_ae
    (twoPhotonLuminosity_integrand_nonneg_ae hk₁ hk₂ hP))

/-- For charged beams at positive energies and nonzero coupling, the luminosity is strictly
positive exactly when the surviving part of the allowed impact-parameter domain has positive
measure. -/
theorem twoPhotonLuminosity_pos_iff (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hZ₁ : s.charge ≠ 0) (hZ₂ : t.charge ≠ 0) (hα : α ≠ 0)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : AEStronglyMeasurable P) (hP₀ : ∀ᵐ b, 0 ≤ P b) {C : ℝ} (hC : ∀ᵐ b, P b ≤ C) :
    0 < twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ ↔
      0 < volume ({b : Space 2 × Space 2 | 0 < P (b.1 - b.2)} ∩
        ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖})) := by
  rw [twoPhotonLuminosity_eq_sq_mul, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hα),
    twoPhotonLuminosity_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_ae (twoPhotonLuminosity_integrand_nonneg_ae hk₁.le hk₂.le hP₀))
    (integrableOn_twoPhotonLuminosity_integrand hs ht hR₁ hR₂ hk₁ hk₂ hP
      ((hP₀.and hC).mono fun b hb ↦ (abs_of_nonneg hb.1).trans_le hb.2))]
  refine Iff.of_eq (congrArg (fun m : ENNReal ↦ 0 < m) (measure_congr ?_))
  filter_upwards [(quasiMeasurePreserving_sub volume volume).ae hP₀] with b hb
  simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, Function.mem_support]
  refine and_congr_left fun ⟨h₁, h₂⟩ ↦ ?_
  have hs' := photonFluxImpact_pos hZ₁ one_pos hs (hR₁.trans h₁) hk₁
  have ht' := photonFluxImpact_pos hZ₂ one_pos ht (hR₂.trans h₂) hk₂
  rw [mul_ne_zero_iff, and_iff_right (mul_pos hs' ht').ne', ne_comm, hb.lt_iff_ne]

/-- With unit survival probability, the two impact parameters integrate independently. -/
@[simp]
theorem twoPhotonLuminosity_one (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    twoPhotonLuminosity s t α R₁ R₂ 1 k₁ k₂ =
      s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ := by
  simp only [twoPhotonLuminosity_def, Pi.one_apply, mul_one]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul
    (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k₁)
    (fun b : Space 2 ↦ t.photonFluxImpact α ‖b‖ k₂),
    ← photonFlux_eq_integral_photonFluxImpact_norm (s := s) hs hR₁ hk₁,
    ← photonFlux_eq_integral_photonFluxImpact_norm (s := t) ht hR₂ hk₂]

/-- The difference between the product of the integrated fluxes and the weighted luminosity
is the luminosity weighted by `1 - P`. For a survival probability this is the contribution
weighted by the probability of hadronic interaction. -/
theorem photonFlux_mul_sub_twoPhotonLuminosity (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * P (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖})) :
    s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ -
        twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ =
      twoPhotonLuminosity s t α R₁ R₂ (1 - P) k₁ k₂ := by
  rw [← twoPhotonLuminosity_one hs ht hR₁ hR₂ hk₁ hk₂]
  symm
  apply twoPhotonLuminosity_sub _ hP
  simpa only [Pi.one_apply, mul_one] using integrableOn_fluxImpact_mul hs ht hR₁ hR₂ hk₁ hk₂

/-- The luminosity is monotone in an almost everywhere nonnegative separation weight
when the integrand for the larger weight is integrable. -/
theorem twoPhotonLuminosity_mono (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hP : ∀ᵐ b, 0 ≤ P b) (hPQ : ∀ᵐ b, P b ≤ Q b)
    (hQ : IntegrableOn (fun b : Space 2 × Space 2 ↦
      s.photonFluxImpact α ‖b.1‖ k₁ * t.photonFluxImpact α ‖b.2‖ k₂ * Q (b.1 - b.2))
      ({b : Space 2 | R₁ < ‖b‖} ×ˢ {b : Space 2 | R₂ < ‖b‖})) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ ≤ twoPhotonLuminosity s t α R₁ R₂ Q k₁ k₂ := by
  rw [twoPhotonLuminosity_def, twoPhotonLuminosity_def]
  refine integral_mono_of_nonneg
    (ae_restrict_of_ae (twoPhotonLuminosity_integrand_nonneg_ae hk₁ hk₂ hP)) hQ ?_
  filter_upwards [ae_restrict_of_ae ((quasiMeasurePreserving_sub volume volume).ae hPQ)] with b hb
  exact mul_le_mul_of_nonneg_left hb (fluxImpact_mul_nonneg hk₁ hk₂ b)

/-- A survival probability can only lower the luminosity compared with independent fluxes. -/
theorem twoPhotonLuminosity_le_photonFlux_mul (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP₀ : ∀ᵐ b, 0 ≤ P b) (hP₁ : ∀ᵐ b, P b ≤ 1) :
    twoPhotonLuminosity s t α R₁ R₂ P k₁ k₂ ≤
      s.photonFlux α R₁ k₁ * t.photonFlux α R₂ k₂ := by
  rw [← twoPhotonLuminosity_one hs ht hR₁ hR₂ hk₁ hk₂]
  exact twoPhotonLuminosity_mono hk₁.le hk₂.le hP₀ hP₁
    (by simpa using integrableOn_fluxImpact_mul hs ht hR₁ hR₂ hk₁ hk₂)

end EpsilonEridani.QFT.Scattering.Photoproduction
