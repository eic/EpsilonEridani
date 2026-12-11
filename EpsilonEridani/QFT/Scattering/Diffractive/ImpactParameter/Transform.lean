/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Kernel

/-!
# The impact-parameter transform of a radial profile

An azimuthally symmetric profile `f(|b|)` on the transverse impact-parameter plane has the
two-dimensional Fourier transform

  `F(Δ) = 2π ∫₀^∞ K(Δ, b) b f(b) db`

at transverse momentum transfer `Δ`, where `K(Δ, b) = J₀(Δ b)` is the angular-average kernel of
`EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Kernel`. Its moments in impact parameter
are `Mₙ = ∫ |b|ⁿ f(|b|) d²b = 2π ∫₀^∞ bⁿ⁺¹ f(b) db`, so `M₀ = F(0)` is the forward value and
`M₂ / M₀` is the normalised second moment (the mean square impact parameter `⟨b²⟩` when `f ≥ 0`).
The coherent diffractive amplitude at momentum transfer `t = -Δ²` is the transform of the
target's profile, and the coherent cross section `dσ/dt` is proportional to its squared modulus.

This file defines the transform and the moments and proves their basic properties:

* `impactParameterTransform_apply_neg`: `F` is even in `Δ`, so it is a function of `t = -Δ²`;
* `impactParameterTransform_apply_zero`: `F(0) = M₀`;
* `impactParameterMoment_nonneg`: the moments of a non-negative profile are non-negative;
* `integrableOn_impactParameterKernel_smul`: the integrand of `F(Δ)` is integrable once `b f(b)`
  is, so the transform is well defined;
* `impactParameterTransform_zero`, `impactParameterTransform_smul`, `impactParameterTransform_neg`,
  `impactParameterTransform_add`, `impactParameterTransform_sub` and their `impactParameterMoment`
  counterparts: the transform and the moments are linear in the profile;
* `impactParameterTransform_sub_impactParameterMoment_zero`: `F(Δ) - M₀` is the transform of
  `K(Δ, b) - 1`;
* `norm_impactParameterTransform_le` and
  `abs_impactParameterTransform_le_impactParameterMoment_zero`: `F` is bounded by the integral of
  `|f|`, and for a non-negative profile `|F(Δ)| ≤ M₀ = F(0)`, so the coherent cross section is
  largest in the forward direction.

The forward slope of the transform is in
`EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Slope`.

## References

* H. Kowalski, L. Motyka and G. Watt, *Exclusive diffractive processes at HERA within the dipole
  picture*, Phys. Rev. D **74** (2006) 074016, §2.
-/

public section

open MeasureTheory Set
open scoped Real

namespace EpsilonEridani.QFT.Scattering.Diffractive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The impact-parameter transform `F(Δ) = 2π ∫₀^∞ K(Δ, b) b f(b) db` of a radial profile `f`: the
two-dimensional Fourier transform of the azimuthally symmetric function `f(|b|)` of the transverse
plane, at transverse momentum transfer `Δ`. -/
noncomputable def impactParameterTransform (f : ℝ → E) (Δ : ℝ) : E :=
  (2 * π) • ∫ b in Ioi 0, impactParameterKernel Δ b • b • f b

theorem impactParameterTransform_def (f : ℝ → E) (Δ : ℝ) :
    impactParameterTransform f Δ = (2 * π) • ∫ b in Ioi 0, impactParameterKernel Δ b • b • f b :=
  (rfl)

/-- The `n`-th moment `Mₙ = 2π ∫₀^∞ bⁿ⁺¹ f(b) db` of a radial profile `f` in impact parameter: the
integral of `|b|ⁿ f(|b|)` over the transverse plane. -/
noncomputable def impactParameterMoment (n : ℕ) (f : ℝ → E) : E :=
  (2 * π) • ∫ b in Ioi 0, b ^ (n + 1) • f b

theorem impactParameterMoment_def (n : ℕ) (f : ℝ → E) :
    impactParameterMoment n f = (2 * π) • ∫ b in Ioi 0, b ^ (n + 1) • f b :=
  (rfl)

/-- The transform is even in the momentum transfer, so it is a function of `t = -Δ²`. -/
@[simp]
theorem impactParameterTransform_apply_neg (f : ℝ → E) (Δ : ℝ) :
    impactParameterTransform f (-Δ) = impactParameterTransform f Δ := by
  simp only [impactParameterTransform_def, impactParameterKernel_neg_left]

/-- In the forward direction the transform is the zeroth moment, the plain integral of the
profile over the transverse plane. -/
@[simp]
theorem impactParameterTransform_apply_zero (f : ℝ → E) :
    impactParameterTransform f 0 = impactParameterMoment 0 f := by
  simp only [impactParameterTransform_def, impactParameterMoment_def,
    impactParameterKernel_zero_left, one_smul, zero_add, pow_one]

/-- The transform of the zero profile vanishes. -/
@[simp]
theorem impactParameterTransform_zero (Δ : ℝ) : impactParameterTransform (0 : ℝ → E) Δ = 0 := by
  simp only [impactParameterTransform_def, Pi.zero_apply, smul_zero, integral_zero]

/-- The moments of the zero profile vanish. -/
@[simp]
theorem impactParameterMoment_zero_right (n : ℕ) : impactParameterMoment n (0 : ℝ → E) = 0 := by
  simp only [impactParameterMoment_def, Pi.zero_apply, smul_zero, integral_zero]

/-- The transform is linear in the profile: it commutes with negation. -/
@[simp]
theorem impactParameterTransform_neg (f : ℝ → E) (Δ : ℝ) :
    impactParameterTransform (-f) Δ = -impactParameterTransform f Δ := by
  simp only [impactParameterTransform_def, Pi.neg_apply, smul_neg, integral_neg]

/-- The moments are linear in the profile: they commute with negation. -/
@[simp]
theorem impactParameterMoment_neg (n : ℕ) (f : ℝ → E) :
    impactParameterMoment n (-f) = -impactParameterMoment n f := by
  simp only [impactParameterMoment_def, Pi.neg_apply, smul_neg, integral_neg]

/-- The transform is linear in the profile: it commutes with scalar multiplication. -/
@[simp]
theorem impactParameterTransform_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (Δ : ℝ) :
    impactParameterTransform (c • f) Δ = c • impactParameterTransform f Δ := by
  simp only [impactParameterTransform_def, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- The moments are linear in the profile: they commute with scalar multiplication. -/
@[simp]
theorem impactParameterMoment_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (n : ℕ) (c : 𝕜) (f : ℝ → E) :
    impactParameterMoment n (c • f) = c • impactParameterMoment n f := by
  simp only [impactParameterMoment_def, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- The moments are additive in the profile, for profiles whose moments exist. -/
theorem impactParameterMoment_add (n : ℕ) {f g : ℝ → E}
    (hf : IntegrableOn (fun b => b ^ (n + 1) • f b) (Ioi 0))
    (hg : IntegrableOn (fun b => b ^ (n + 1) • g b) (Ioi 0)) :
    impactParameterMoment n (f + g) = impactParameterMoment n f + impactParameterMoment n g := by
  simp only [impactParameterMoment_def, Pi.add_apply, smul_add, integral_add hf hg]

/-- The moments are subtractive in the profile, for profiles whose moments exist. -/
theorem impactParameterMoment_sub (n : ℕ) {f g : ℝ → E}
    (hf : IntegrableOn (fun b => b ^ (n + 1) • f b) (Ioi 0))
    (hg : IntegrableOn (fun b => b ^ (n + 1) • g b) (Ioi 0)) :
    impactParameterMoment n (f - g) = impactParameterMoment n f - impactParameterMoment n g := by
  simp only [impactParameterMoment_def, Pi.sub_apply, smul_sub, integral_sub hf hg]

/-- The moments of a non-negative profile are non-negative. -/
theorem impactParameterMoment_nonneg (n : ℕ) {f : ℝ → ℝ} (hf : ∀ b, 0 < b → 0 ≤ f b) :
    0 ≤ impactParameterMoment n f := by
  rw [impactParameterMoment_def, smul_eq_mul]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun b hb => ?_)
  exact smul_nonneg (pow_nonneg (le_of_lt hb) _) (hf b hb)

/-- The integrand `K(Δ, b) b f(b)` of the transform is integrable on `(0, ∞)` once `b f(b)` is, the
kernel being bounded by `1`: the transform of a profile with a zeroth moment is well defined. -/
theorem integrableOn_impactParameterKernel_smul {f : ℝ → E}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0)) (Δ : ℝ) :
    IntegrableOn (fun b => impactParameterKernel Δ b • b • f b) (Ioi 0) :=
  h₁.bdd_smul 1 (continuous_const.impactParameterKernel continuous_id).aestronglyMeasurable
    (ae_of_all _ fun b => by
      simpa only [Real.norm_eq_abs] using abs_impactParameterKernel_le_one Δ b)

/-- The transform is additive in the profile, for profiles whose zeroth moments exist. -/
theorem impactParameterTransform_add {f g : ℝ → E} (hf : IntegrableOn (fun b => b • f b) (Ioi 0))
    (hg : IntegrableOn (fun b => b • g b) (Ioi 0)) (Δ : ℝ) :
    impactParameterTransform (f + g) Δ =
      impactParameterTransform f Δ + impactParameterTransform g Δ := by
  simp only [impactParameterTransform_def, Pi.add_apply, smul_add,
    integral_add (integrableOn_impactParameterKernel_smul hf Δ)
      (integrableOn_impactParameterKernel_smul hg Δ)]

/-- The transform is subtractive in the profile, for profiles whose zeroth moments exist. -/
theorem impactParameterTransform_sub {f g : ℝ → E} (hf : IntegrableOn (fun b => b • f b) (Ioi 0))
    (hg : IntegrableOn (fun b => b • g b) (Ioi 0)) (Δ : ℝ) :
    impactParameterTransform (f - g) Δ =
      impactParameterTransform f Δ - impactParameterTransform g Δ := by
  simp only [impactParameterTransform_def, Pi.sub_apply, smul_sub,
    integral_sub (integrableOn_impactParameterKernel_smul hf Δ)
      (integrableOn_impactParameterKernel_smul hg Δ)]

/-- The departure of the transform from its forward value is the transform of `K(Δ, b) - 1`:
`F(Δ) - M₀ = 2π ∫₀^∞ (K(Δ, b) - 1) b f(b) db`, for a profile whose zeroth moment exists. -/
theorem impactParameterTransform_sub_impactParameterMoment_zero {f : ℝ → E}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0)) (Δ : ℝ) :
    impactParameterTransform f Δ - impactParameterMoment 0 f =
      (2 * π) • ∫ b in Ioi 0, (impactParameterKernel Δ b - 1) • b • f b := by
  rw [← impactParameterTransform_apply_zero, impactParameterTransform_def,
    impactParameterTransform_def, ← smul_sub,
    ← integral_sub (integrableOn_impactParameterKernel_smul h₁ Δ)
      (integrableOn_impactParameterKernel_smul h₁ 0)]
  simp only [impactParameterKernel_zero_left, sub_smul, one_smul]

/-- The transform is bounded by the integral of `|f|` over the transverse plane:
`‖F(Δ)‖ ≤ 2π ∫₀^∞ ‖b f(b)‖ db`. -/
theorem norm_impactParameterTransform_le {f : ℝ → E}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0)) (Δ : ℝ) :
    ‖impactParameterTransform f Δ‖ ≤ 2 * π * ∫ b in Ioi 0, ‖b • f b‖ := by
  rw [impactParameterTransform_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le h₁.norm (ae_of_all _ fun b => ?_))
    (by positivity)
  rw [norm_smul (impactParameterKernel Δ b), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_impactParameterKernel_le_one Δ b)

/-- For a non-negative profile the transform is largest in the forward direction:
`|F(Δ)| ≤ M₀ = F(0)`. Hence the coherent cross section, proportional to `F(Δ)²`, is maximal at
`t = 0`. -/
theorem abs_impactParameterTransform_le_impactParameterMoment_zero {f : ℝ → ℝ}
    (hf : ∀ b, 0 < b → 0 ≤ f b) (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0)) (Δ : ℝ) :
    |impactParameterTransform f Δ| ≤ impactParameterMoment 0 f := by
  calc |impactParameterTransform f Δ| = ‖impactParameterTransform f Δ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ 2 * π * ∫ b in Ioi 0, ‖b • f b‖ := norm_impactParameterTransform_le h₁ Δ
    _ = impactParameterMoment 0 f := by
      rw [impactParameterMoment_def, smul_eq_mul, zero_add]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      rw [pow_one]
      exact Real.norm_of_nonneg (smul_nonneg (le_of_lt hb) (hf b hb))

end EpsilonEridani.QFT.Scattering.Diffractive
