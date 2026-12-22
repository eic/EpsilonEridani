/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Large-energy asymptotics of the equivalent-photon flux

At large dimensionless argument `ξ = k b_min / γ`, the integrated photon flux profile is
asymptotic to `(π/4) exp(-2ξ)`. The coefficient and the rate follow from the common Hankel
asymptotic of the modified Bessel functions and the tail integral representation of the
profile. The result gives the exact leading large-energy spectrum of a point source.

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
`photonFluxProfile ξ ∼ (π/4) exp(-2ξ)` as `ξ → ∞`. The tail integral gives the
coefficient without subtracting nearly equal leading Bessel terms. -/
theorem isEquivalent_photonFluxProfile_atTop :
    photonFluxProfile ~[atTop] fun ξ ↦ π / 4 * exp (-(2 * ξ)) := by
  have hexp (ξ : ℝ) :
      (∫ x in Ioi ξ, π / 2 * exp (-(2 * x))) = π / 4 * exp (-(2 * ξ)) := by
    simp_rw [← neg_mul, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
    ring
  have h := (isEquivalent_mul_besselK_sq_atTop 1).isLittleO
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (isLittleO_iff.1 h hε)
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with ξ hξR hξ
  have hf := integrableOn_mul_besselK_one_sq_Ioi hξ
  have hg : IntegrableOn (fun x : ℝ ↦ π / 2 * exp (-(2 * x))) (Ioi ξ) := by
    rw [show (fun x : ℝ ↦ π / 2 * exp (-(2 * x))) =
      (fun x ↦ π / 2 * exp ((-2) * x)) by simp only [neg_mul]]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) ξ).const_mul (π / 2)
  simp only [Pi.sub_apply, photonFluxProfile_eq_integral hξ, ← hexp ξ, ← integral_sub hf hg]
  rw [hexp, Real.norm_of_nonneg (show 0 ≤ π / 4 * exp (-(2 * ξ)) by positivity)]
  calc
    ‖∫ x in Ioi ξ, x * besselK 1 x ^ 2 - π / 2 * exp (-(2 * x))‖ ≤
        ∫ x in Ioi ξ, ‖x * besselK 1 x ^ 2 - π / 2 * exp (-(2 * x))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi ξ, ε * (π / 2 * exp (-(2 * x))) := by
      refine setIntegral_mono_on (hf.sub hg).norm (hg.const_mul ε) measurableSet_Ioi ?_
      intro x hx
      simpa only [Pi.sub_apply, Real.norm_of_nonneg (by positivity :
        0 ≤ π / 2 * exp (-(2 * x)))] using hR x (hξR.trans hx.le)
    _ = ε * (π / 4 * exp (-(2 * ξ))) := by rw [integral_const_mul, hexp]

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
