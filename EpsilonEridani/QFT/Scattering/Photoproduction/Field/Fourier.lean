/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Field.Coulomb
public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Fourier
import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions
import TauCeti.Analysis.Fourier.Continuous

/-!
# Frequency content of the Coulomb pulse

The time Fourier transform of the transverse electric field of a uniformly moving charge, at
fixed nonzero transverse distance, is proportional to the modified Bessel function `K₁`. The
argument is `k b/(γ |β|)` for angular frequency `k`, transverse distance `b` and nonzero signed
speed `β`. This is the transverse field entering the equivalent-photon spectrum, with the exact
speed retained.

The convention is `∫ f(t) exp(-ikt) dt`, the unnormalized Mathlib Fourier transform at
`k/(2π)`. For these real even pulses this is `√(2π)` times Jackson's normalized transform
with the opposite phase sign.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §§13.3 and 15.4, and Problem 13.3.
-/

public section

noncomputable section

open Real LorentzGroup
open scoped FourierTransform

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.Electromagnetism

private theorem pulseComponent_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) (i : Fin 3) :
    (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) =
      (↑(q * γ β * s i) : ℂ) •
        (fun t : ℝ ↦ (↑((‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)) := by
  funext t
  rw [boostedCoulombTransverseElectricField_at_plane_apply q hβ s hs hb t i]
  simp

/-- At nonzero transverse distance the time Fourier transform of each component of the
Coulomb pulse is integrable over ordinary frequencies. -/
theorem integrable_fourier_boostedCoulombTransverseElectricField_at_plane_apply
    (q : ℝ) {β : ℝ} (hβ : |β| < 1) (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0)
    (hb : 0 < ‖s‖) (i : Fin 3) :
    MeasureTheory.Integrable (𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ))) := by
  have hc : 0 < γ β * |β| := mul_pos (γ_pos hβ) (abs_pos.2 hβ₀)
  rw [pulseComponent_eq q hβ s hs hb i, Real.fourier_const_smul]
  exact (integrable_fourier_sq_add_sq_rpow_neg hb.ne' hc.ne'
    (by norm_num : (1 / 2 : ℝ) < 3 / 2)).smul _

/-- The time Fourier transform of each transverse electric field component at a lab position
`s` with `s 0 = 0`, for a charge moving with nonzero signed speed `β`. The angular frequency `k` is
positive and the distance `‖s‖` to the trajectory is nonzero. The convention is the unnormalized
`∫ f(t) exp(-ikt) dt` (Mathlib's `𝓕` at `k/(2π)`), equal to `√(2π)` times Jackson's transform
for this even pulse. -/
theorem fourier_boostedCoulombTransverseElectricField_at_plane (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    {k : ℝ} (hk : 0 < k) (i : Fin 3) :
    𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) (k / (2 * π)) =
      ((2 * q * γ β * s i * k / ((γ β * |β|) ^ 2 * ‖s‖) *
        besselK 1 (‖s‖ * k / (γ β * |β|)) : ℝ) : ℂ) := by
  have hc : 0 < γ β * |β| := mul_pos (γ_pos hβ) (abs_pos.2 hβ₀)
  rw [pulseComponent_eq q hβ s hs hb i, Real.fourier_const_smul, Pi.smul_apply,
    fourier_sq_add_sq_rpow_neg_three_halves hb hc hk]
  simp only [smul_eq_mul]
  push_cast
  field_simp

/-- The squared spectral magnitude of the transverse electric pulse, summed over all spatial
components. The transform is `∫ f(t) exp(-ikt) dt` (Mathlib's `𝓕` at `k/(2π)`), equal to
`√(2π)` times Jackson's normalized transform for this even pulse. This squared magnitude is
the field factor for the frequency-differential energy flux with the unnormalized convention. -/
theorem sum_sq_norm_fourier_boostedCoulombTransverseElectricField_at_plane (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    {k : ℝ} (hk : 0 < k) :
    ∑ i : Fin 3, ‖𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) (k / (2 * π))‖ ^ 2 =
      (2 * q * γ β * k / (γ β * |β|) ^ 2 * besselK 1 (‖s‖ * k / (γ β * |β|))) ^ 2 := by
  simp_rw [fourier_boostedCoulombTransverseElectricField_at_plane q hβ hβ₀ s hs hb hk,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have he (i : Fin 3) :
      (2 * q * γ β * s i * k / ((γ β * |β|) ^ 2 * ‖s‖) *
        besselK 1 (‖s‖ * k / (γ β * |β|))) ^ 2 =
      (2 * q * γ β * k / (γ β * |β|) ^ 2 * besselK 1 (‖s‖ * k / (γ β * |β|))) ^ 2 *
        (s i) ^ 2 / ‖s‖ ^ 2 := by ring
  simp_rw [he, ← Finset.sum_div, ← Finset.mul_sum, ← Space.norm_sq_eq]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')

end EpsilonEridani.QFT.Scattering.Photoproduction
