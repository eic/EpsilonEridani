/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Integral.AsymptoticsExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Large-energy asymptotics of the equivalent-photon flux

At large dimensionless argument `ξ = k b_min / γ`, the integrated photon flux profile is
asymptotic to `(π/4) exp(-2ξ)`. The coefficient and the rate follow from the common Hankel
asymptotic of the modified Bessel functions and the tail integral representation of the
profile. The result gives the exact leading large-energy spectrum of a point source, and shows
that dilating the argument by `c > 1` makes the profile negligible beside the undilated one
(`tendsto_photonFluxProfile_const_mul_div_atTop_nhds_zero`).

## References

* C. A. Bertulani and G. Baur, *Electromagnetic processes in relativistic heavy ion collisions*,
  Phys. Rep. **163** (1988) 299.
* NIST Digital Library of Mathematical Functions, equation 10.40.2.
-/

public section

noncomputable section

open Real Set Filter Topology MeasureTheory Asymptotics

namespace EpsilonEridani.QFT.Scattering.Photoproduction

namespace Flux

/-- The point-source photon flux profile has the exact exponential asymptotic
`photonFluxProfile ξ ∼ (π/4) exp(-2ξ)` as `ξ → ∞`. -/
theorem isEquivalent_photonFluxProfile_atTop :
    photonFluxProfile ~[atTop] fun ξ ↦ π / 4 * exp (-(2 * ξ)) := by
  have hexp (ξ : ℝ) :
      (∫ x in Ioi ξ, π / 2 * exp (-(2 * x))) = π / 4 * exp (-(2 * ξ)) := by
    simp_rw [← neg_mul, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
    ring
  have hf : ∀ᶠ ξ : ℝ in atTop, IntegrableOn (fun x ↦ x * besselK 1 x ^ 2) (Ioi ξ) :=
    (eventually_gt_atTop 0).mono fun _ hξ ↦ integrableOn_mul_besselK_one_sq_Ioi hξ
  have hg (ξ : ℝ) : IntegrableOn (fun x : ℝ ↦ π / 2 * exp (-(2 * x))) (Ioi ξ) := by
    simpa only [IntegrableOn, neg_mul] using
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) ξ).const_mul (π / 2)
  have h := (isEquivalent_mul_besselK_sq_atTop 1).integral_Ioi_of_nonneg
    (.of_forall fun _ ↦ by positivity) hf (.of_forall hg)
  exact (h.congr_left ((eventually_gt_atTop 0).mono fun _ hξ ↦
    (photonFluxProfile_eq_integral hξ).symm)).congr_right (.of_forall hexp)

/-- **A dilated profile is negligible beside the undilated one at large argument:** for `c > 1`,
`photonFluxProfile (c ξ) / photonFluxProfile ξ → 0` as `ξ → ∞`. The proof compares both with
`isEquivalent_photonFluxProfile_atTop`. -/
theorem tendsto_photonFluxProfile_const_mul_div_atTop_nhds_zero {c : ℝ} (hc : 1 < c) :
    Tendsto (fun ξ ↦ photonFluxProfile (c * ξ) / photonFluxProfile ξ) atTop (𝓝 0) := by
  have hscale : Tendsto (fun ξ : ℝ ↦ c * ξ) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have h := (isEquivalent_photonFluxProfile_atTop.comp_tendsto hscale).div
    isEquivalent_photonFluxProfile_atTop
  refine h.symm.tendsto_nhds ?_
  have hexp : Tendsto (fun ξ : ℝ ↦ exp (-(2 * (c - 1) * ξ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by linarith))
  refine hexp.congr fun ξ ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply]
  rw [mul_div_mul_left _ _ (by positivity), ← exp_sub]
  congr 1
  ring

end Flux

namespace Kinematics.ChargedSource

open Flux

/-- For positive cutoff and Lorentz factor the integrated number spectrum at high photon
energy is asymptotic to `(Z² α / (2 k)) exp(-2 k b_min / γ)`. This gives the leading
prefactor as well as the coherence-cutoff exponential rate. -/
theorem isEquivalent_photonFlux_atTop (s : ChargedSource) {bMin : ℝ}
    (hγ : 0 < s.gamma) (hb : 0 < bMin) (α : ℝ) :
    (fun k ↦ s.photonFlux α bMin k) ~[atTop]
      fun k ↦ s.charge ^ 2 * α / (2 * k) * exp (-(2 * (k * bMin / s.gamma))) := by
  have hscale : Tendsto (fun k : ℝ ↦ k * bMin / s.gamma) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_assoc, id_eq] using
      (tendsto_id.atTop_mul_const (by positivity : 0 < bMin * s.gamma⁻¹))
  have h := (IsEquivalent.refl (u := fun k : ℝ ↦ 2 * s.charge ^ 2 * α / π / k)).mul
    (isEquivalent_photonFluxProfile_atTop.comp_tendsto hscale)
  refine h.congr_left (Eventually.of_forall fun k ↦ ?_) |>.congr_right ?_
  · simp only [Pi.mul_apply, Function.comp_apply, photonFlux_def]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp [pi_ne_zero]
    ring

end Kinematics.ChargedSource

end EpsilonEridani.QFT.Scattering.Photoproduction
