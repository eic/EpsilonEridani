/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Field.Coulomb
public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Fourier
import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Frequency content of the Coulomb pulse

The time Fourier transform of the transverse electric field of a uniformly moving charge, at
fixed nonzero transverse distance, is proportional to the modified Bessel function `K₁`. The
argument is `k b/(γ |β|)` for angular frequency `k`, transverse distance `b` and nonzero signed
speed `β`. This is the transverse field entering the equivalent-photon spectrum, with the exact
speed retained.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §15.1.
-/

public section

noncomputable section

open Real LorentzGroup
open scoped FourierTransform

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.Electromagnetism

/-- The time Fourier transform of each transverse electric field component at a lab position
`s` with `s 0 = 0`, for a charge moving with nonzero signed speed `β`. The angular frequency `k` is
positive and the distance `‖s‖` to the trajectory is nonzero. -/
theorem fourier_boostedCoulombTransverseElectricField_at_plane (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    {k : ℝ} (hk : 0 < k) (i : Fin 3) :
    𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) (k / (2 * π)) =
      ((2 * q * γ β * s i * k / ((γ β * |β|) ^ 2 * ‖s‖) *
        besselK 1 (‖s‖ * k / (γ β * |β|)) : ℝ) : ℂ) := by
  have hc : 0 < γ β * |β| := mul_pos (γ_pos hβ) (abs_pos.2 hβ₀)
  let f : ℝ → ℂ := fun t ↦ (↑((‖s‖ ^ 2 + t ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)
  have hvec : WithLp.toLp 2 ![0, s 1, s 2] = WithLp.toLp 2 s.val := by
    ext j
    fin_cases j <;> simp [hs]
  have hfun : (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) =
      (↑(q * γ β * s i) : ℂ) • (fun t : ℝ ↦ f ((γ β * |β|) • t)) := by
    funext t
    rw [boostedCoulombTransverseElectricField_at_plane q hβ ⟨t⟩ s hs, hvec]
    simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, f]
    have hr : 0 < ‖s‖ ^ 2 + (γ β * |β| * t) ^ 2 := by positivity
    have hp : (‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ (-(3 / 2) : ℝ) =
        (Real.sqrt (‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hr.le]
      norm_num
    have hsq : (γ β * β * t) ^ 2 = (γ β * |β| * t) ^ 2 := by simp [mul_pow, sq_abs]
    rw [hsq, hp]
    push_cast
    ring
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply, TauCeti.fourier_comp_smul]
  simp only [Module.finrank_self, pow_one, abs_of_pos hc, smul_eq_mul]
  have hfreq : (γ β * |β|)⁻¹ * (k / (2 * π)) = (k / (γ β * |β|)) / (2 * π) := by ring
  rw [hfreq, fourier_rpow_neg_three_halves hb (div_pos hk hc)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- The squared spectral magnitude of the transverse electric pulse, summed over all spatial
components. This is the field factor in the frequency-differential energy flux. -/
theorem sum_norm_fourier_boostedCoulombTransverseElectricField_at_plane_sq (q : ℝ) {β : ℝ}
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
