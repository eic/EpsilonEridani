/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Transform
public import Mathlib.Analysis.Fourier.FourierTransform
public import Physlib.SpaceAndTime.Space.Integrals.Basic
import EpsilonEridani.Mathematics.Analysis.Fourier.Radial
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay

/-!
# The scattering amplitude of an impact-parameter profile

A profile `Γ(b)` on the transverse impact-parameter plane, not necessarily azimuthally symmetric,
has the scattering amplitude

  `a(q) = ∫ exp(-i b · q) Γ(b) d²b`

at transverse momentum transfer `q` (`profileAmplitude`). In this normalisation
`dσ/d|t| = ‖a(q)‖² / (4π)` with `|t| = ‖q‖²`. The definition uses Mathlib's Fourier transform `𝓕`,
whose kernel is `exp(-2πi b · ξ)`, at `ξ = (2π)⁻¹ q`; `profileAmplitude_eq_integral` is the integral
above.

The amplitude is linear in the profile (`profileAmplitude_add`, `profileAmplitude_sub`,
`profileAmplitude_finsetSum`, `profileAmplitude_const_mul`), its forward value is the integral of
the profile (`profileAmplitude_zero`), and it is bounded by the integral of the norm of the profile
(`norm_profileAmplitude_le`). It is continuous in `q` for an integrable profile
(`continuous_profileAmplitude`).

For an azimuthally symmetric profile `f(‖b‖)` the amplitude is the radial transform
`impactParameterTransform f` at `‖q‖` (`profileAmplitude_comp_norm`), so the results on the forward
slope of that transform apply.

## References

* H. Kowalski, L. Motyka and G. Watt, *Exclusive diffractive processes at HERA within the dipole
  picture*, Phys. Rev. D **74** (2006) 074016, §2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace Real

namespace EpsilonEridani.QFT.Scattering.Diffractive

/-- The scattering amplitude `∫ Γ(b) exp(-i b · q) d²b` at transverse momentum transfer `q` of the
impact-parameter profile `Γ`. The factor `(2π)⁻¹` converts `q` to the variable of Mathlib's `𝓕`; see
`profileAmplitude_eq_integral`. -/
def profileAmplitude (Γ : Space 2 → ℂ) (q : Space 2) : ℂ :=
  𝓕 Γ ((2 * π)⁻¹ • q)

/-- The amplitude of a profile is Mathlib's Fourier transform at `(2π)⁻¹ q`. -/
theorem profileAmplitude_def (Γ : Space 2 → ℂ) (q : Space 2) :
    profileAmplitude Γ q = 𝓕 Γ ((2 * π)⁻¹ • q) := (rfl)

/-- The amplitude of a profile in terms of the physical momentum transfer,
`∫ exp(-i b · q) Γ(b) d²b`. -/
theorem profileAmplitude_eq_integral (Γ : Space 2 → ℂ) (q : Space 2) :
    profileAmplitude Γ q = ∫ b, Complex.exp (-(⟪b, q⟫_ℝ * Complex.I)) * Γ b :=
  (TauCeti.integral_exp_smul_eq_fourier Γ q).symm

/-- **The amplitude of an azimuthally symmetric profile** `f(‖b‖)` is the impact-parameter transform
of `f` at the size `‖q‖` of the momentum transfer. -/
theorem profileAmplitude_comp_norm {f : ℝ → ℂ} (hf : IntegrableOn (fun b ↦ b • f b) (Ioi 0))
    (q : Space 2) : profileAmplitude (fun b ↦ f ‖b‖) q = impactParameterTransform f ‖q‖ := by
  have hq (r : ℝ) : 2 * π * ‖(2 * π)⁻¹ • q‖ * r = ‖q‖ * r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg Real.two_pi_pos.le]
    field_simp
  simp only [Complex.real_smul, mul_comm _ (f _)] at hf
  rw [profileAmplitude_def, fourier_radial_of_finrank_eq_two (Space.finrank_eq_dim) hf,
    impactParameterTransform_def]
  simp only [hq, ← ofReal_impactParameterKernel, Complex.real_smul, mul_comm (f _)]
  push_cast
  rfl

/-- The forward amplitude of a profile is its integral over the impact-parameter plane. -/
@[simp]
theorem profileAmplitude_zero (Γ : Space 2 → ℂ) : profileAmplitude Γ 0 = ∫ b, Γ b := by
  rw [profileAmplitude_def, smul_zero, Real.fourier_apply_zero]

/-- The amplitude is bounded at every momentum transfer by the integral of the norm of the
profile. -/
theorem norm_profileAmplitude_le (Γ : Space 2 → ℂ) (q : Space 2) :
    ‖profileAmplitude Γ q‖ ≤ ∫ b, ‖Γ b‖ :=
  Real.norm_fourier_le_integral_norm _ _

/-- The amplitude of an integrable profile is continuous in the momentum transfer. -/
@[fun_prop]
theorem continuous_profileAmplitude {Γ : Space 2 → ℂ} (hΓ : Integrable Γ) :
    Continuous (profileAmplitude Γ) :=
  hΓ.continuous_fourier.comp (continuous_const_smul _)

/-- The amplitude of a sum of two integrable profiles is the sum of the amplitudes. -/
theorem profileAmplitude_add {Γ Γ' : Space 2 → ℂ} (h : Integrable Γ) (h' : Integrable Γ')
    (q : Space 2) :
    profileAmplitude (fun b ↦ Γ b + Γ' b) q = profileAmplitude Γ q + profileAmplitude Γ' q := by
  simp only [profileAmplitude_def]
  exact congrFun (h.fourier_add h') _

/-- The amplitude of a difference of integrable profiles is the difference of the amplitudes. -/
theorem profileAmplitude_sub {Γ Γ' : Space 2 → ℂ} (h : Integrable Γ) (h' : Integrable Γ')
    (q : Space 2) :
    profileAmplitude (fun b ↦ Γ b - Γ' b) q = profileAmplitude Γ q - profileAmplitude Γ' q := by
  simp only [profileAmplitude_def]
  exact congrFun (h.fourier_sub h') _

/-- The amplitude of a finite sum of integrable profiles is the sum of the amplitudes. -/
theorem profileAmplitude_finsetSum {ι : Type*} (s : Finset ι) {Γ : ι → Space 2 → ℂ}
    (h : ∀ i ∈ s, Integrable (Γ i)) (q : Space 2) :
    profileAmplitude (fun b ↦ ∑ i ∈ s, Γ i b) q = ∑ i ∈ s, profileAmplitude (Γ i) q := by
  simp only [profileAmplitude_def, Real.fourier_eq, Finset.smul_sum]
  exact integral_finsetSum s fun i hi ↦ (Real.fourierIntegral_convergent_iff _).2 (h i hi)

/-- Scaling the profile by a constant scales the amplitude by that constant. -/
@[simp]
theorem profileAmplitude_const_mul (c : ℂ) (Γ : Space 2 → ℂ) (q : Space 2) :
    profileAmplitude (fun b ↦ c * Γ b) q = c * profileAmplitude Γ q := by
  simp only [profileAmplitude_def]
  exact congrFun (Real.fourier_const_smul c Γ) _

end EpsilonEridani.QFT.Scattering.Diffractive
