/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Kernel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The impact-parameter transform of a radial profile and its forward slope

An azimuthally symmetric profile `f(|b|)` on the transverse impact-parameter plane has the
two-dimensional Fourier transform

  `F(Δ) = 2π ∫₀^∞ K(Δ, b) b f(b) db`

at transverse momentum transfer `Δ`, where `K(Δ, b) = J₀(Δ b)` is the angular-average kernel of
`EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Kernel`. Its moments in impact parameter
are `Mₙ = ∫ |b|ⁿ f(|b|) d²b = 2π ∫₀^∞ bⁿ⁺¹ f(b) db`, so `M₀ = F(0)` is the forward value and
`M₂ / M₀ = ⟨b²⟩` is the normalised second moment (the mean square impact parameter when `f ≥ 0`).
The coherent diffractive amplitude at momentum transfer `t = -Δ²` is the transform of the
target's profile, and the coherent cross section `dσ/dt` is proportional to its squared modulus.

This file proves that the forward slope of the transform is fixed by the second moment alone:

* `tendsto_impactParameterTransform_sub_div_sq`: `F(Δ) = M₀ - (Δ² / 4) M₂ + o(Δ²)`, the
  integrated form of the expansion `K(Δ, b) = 1 - (Δ b)² / 4 + O((Δ b)⁴)`;
* `hasDerivWithinAt_impactParameterTransform_sqrt_neg`: as a function of `t ≤ 0`, the amplitude
  `F(√(-t))` has derivative `M₂ / 4` at `t = 0` from the physical side;
* `hasDerivWithinAt_log_sq_impactParameterTransform`: the slope theorem — for a real profile with
  `M₀ ≠ 0`, the logarithmic `t`-slope of `F(√(-t))²` at `t = 0` is `B = ⟨b²⟩ / 2`. The amplitude
  contributes `⟨b²⟩ / 4`, from the coefficient `1 / 4` of the kernel's expansion, and squaring
  doubles it;
* `abs_impactParameterTransform_le_apply_zero`: for a non-negative profile `|F(Δ)| ≤ F(0)`, so the
  coherent cross section is largest in the forward direction.

The hypotheses are exactly that `M₀` and `M₂` exist: `b f(b)` and `b³ f(b)` are integrable on
`(0, ∞)`. The limit is taken under the integral sign by dominated convergence, with the domination
`|K(Δ, b) - 1| / Δ² ≤ b² / 4` supplied by the kernel's second-order bound.

## References

* H. Kowalski, L. Motyka and G. Watt, *Exclusive diffractive processes at HERA within the dipole
  picture*, Phys. Rev. D **74** (2006) 074016, §2.
* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255.
-/

public section

open Filter MeasureTheory Set Topology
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
theorem impactParameterTransform_neg (f : ℝ → E) (Δ : ℝ) :
    impactParameterTransform f (-Δ) = impactParameterTransform f Δ := by
  simp only [impactParameterTransform_def, impactParameterKernel_neg_left]

/-- In the forward direction the transform is the zeroth moment, the plain integral of the
profile over the transverse plane. -/
@[simp]
theorem impactParameterTransform_apply_zero (f : ℝ → E) :
    impactParameterTransform f 0 = impactParameterMoment 0 f := by
  simp only [impactParameterTransform_def, impactParameterMoment_def,
    impactParameterKernel_zero_left, one_smul, zero_add, pow_one]

/-- The moments of a non-negative profile are non-negative. -/
theorem impactParameterMoment_nonneg (n : ℕ) {f : ℝ → ℝ} (hf : ∀ b, 0 < b → 0 ≤ f b) :
    0 ≤ impactParameterMoment n f := by
  rw [impactParameterMoment_def, smul_eq_mul]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun b hb => ?_)
  exact smul_nonneg (pow_nonneg (le_of_lt hb) _) (hf b hb)

/-- The integrand of the transform is integrable once `b f(b)` is, the kernel being bounded. -/
private theorem integrableOn_impactParameterKernel_smul {f : ℝ → E}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0)) (Δ : ℝ) :
    IntegrableOn (fun b => impactParameterKernel Δ b • b • f b) (Ioi 0) :=
  h₁.bdd_smul 1 (continuous_impactParameterKernel_right Δ).aestronglyMeasurable
    (ae_of_all _ fun b => by
      simpa only [Real.norm_eq_abs] using abs_impactParameterKernel_le_one Δ b)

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
`|F(Δ)| ≤ F(0)`. Hence the coherent cross section, proportional to `F(Δ)²`, is maximal at
`t = 0`. -/
theorem abs_impactParameterTransform_le_apply_zero {f : ℝ → ℝ} (hf : ∀ b, 0 < b → 0 ≤ f b)
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0)) (Δ : ℝ) :
    |impactParameterTransform f Δ| ≤ impactParameterTransform f 0 := by
  calc |impactParameterTransform f Δ| = ‖impactParameterTransform f Δ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ 2 * π * ∫ b in Ioi 0, ‖b • f b‖ := norm_impactParameterTransform_le h₁ Δ
    _ = impactParameterTransform f 0 := by
      rw [impactParameterTransform_apply_zero, impactParameterMoment_def, smul_eq_mul, zero_add]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      rw [pow_one]
      exact Real.norm_of_nonneg (smul_nonneg (le_of_lt hb) (hf b hb))

/-- The forward expansion of the transform, `F(Δ) = M₀ - (Δ² / 4) M₂ + o(Δ²)`: the difference
quotient `(F(Δ) - F(0)) / Δ²` tends to `-M₂ / 4` as `Δ → 0`, for a profile whose zeroth and second
moments exist. -/
theorem tendsto_impactParameterTransform_sub_div_sq {f : ℝ → E}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0))
    (h₃ : IntegrableOn (fun b => b ^ 3 • f b) (Ioi 0)) :
    Tendsto (fun Δ => (Δ ^ 2)⁻¹ • (impactParameterTransform f Δ - impactParameterTransform f 0))
      (𝓝[≠] 0) (𝓝 (-(4⁻¹ : ℝ) • impactParameterMoment 2 f)) := by
  -- The difference quotient is the transform of `(K(Δ, b) - 1) / Δ²` against `b f(b)`.
  have hquot : ∀ Δ : ℝ,
      (Δ ^ 2)⁻¹ • (impactParameterTransform f Δ - impactParameterTransform f 0) =
        (2 * π) • ∫ b in Ioi 0, ((impactParameterKernel Δ b - 1) / Δ ^ 2) • b • f b := by
    intro Δ
    rw [impactParameterTransform_def, impactParameterTransform_def, ← smul_sub,
      ← integral_sub (integrableOn_impactParameterKernel_smul h₁ Δ)
        (integrableOn_impactParameterKernel_smul h₁ 0), smul_comm, ← integral_smul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [impactParameterKernel_zero_left, smul_smul, ← sub_smul]
    congr 1
    ring
  -- Its limit is the transform of `-b² / 4`, which is `-M₂ / 4`.
  have hlim : (2 * π) • ∫ b in Ioi 0, (-(b ^ 2 / 4)) • b • f b =
      -(4⁻¹ : ℝ) • impactParameterMoment 2 f := by
    have : ∀ b : ℝ, (-(b ^ 2 / 4)) • b • f b = (-(4⁻¹ : ℝ)) • b ^ 3 • f b := fun b => by
      rw [smul_smul, smul_smul]
      ring_nf
    simp only [this, integral_smul, impactParameterMoment_def, smul_comm (2 * π)]
  simp only [hquot, ← hlim]
  refine Tendsto.const_smul ?_ _
  -- Dominated convergence, with domination `|K(Δ, b) - 1| / Δ² ≤ b² / 4`.
  refine tendsto_integral_filter_of_dominated_convergence (fun b => ‖b ^ 3 • f b‖ / 4) ?_ ?_
    (h₃.norm.div_const 4) (ae_of_all _ fun b =>
      (tendsto_impactParameterKernel_sub_one_div_sq b).smul_const _)
  · exact Eventually.of_forall fun Δ =>
      ((((continuous_impactParameterKernel_right Δ).sub continuous_const).div_const
        _).aestronglyMeasurable).smul h₁.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun b (hb : 0 < b) => ?_)
    have hΔ2 : 0 < Δ ^ 2 := by positivity
    have hK : |impactParameterKernel Δ b - 1| / Δ ^ 2 ≤ b ^ 2 / 4 := by
      rw [div_le_iff₀ hΔ2]
      calc |impactParameterKernel Δ b - 1| ≤ (Δ * b) ^ 2 / 4 :=
            abs_impactParameterKernel_sub_one_le Δ b
        _ = b ^ 2 / 4 * Δ ^ 2 := by ring
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_of_pos hΔ2, abs_of_pos hb, abs_of_pos (pow_pos hb 3)]
    calc |impactParameterKernel Δ b - 1| / Δ ^ 2 * (b * ‖f b‖)
        ≤ b ^ 2 / 4 * (b * ‖f b‖) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = b ^ 3 * ‖f b‖ / 4 := by ring

/-- The forward `t`-derivative of the amplitude: as a function of the momentum transfer `t ≤ 0`,
the transform `F(√(-t))` has derivative `M₂ / 4` at `t = 0`, taken from the physical side. -/
theorem hasDerivWithinAt_impactParameterTransform_sqrt_neg {f : ℝ → E}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0))
    (h₃ : IntegrableOn (fun b => b ^ 3 • f b) (Ioi 0)) :
    HasDerivWithinAt (fun t => impactParameterTransform f √(-t))
      ((4⁻¹ : ℝ) • impactParameterMoment 2 f) (Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
  -- `t ↦ √(-t)` sends `t → 0⁻` to `Δ → 0` with `Δ ≠ 0`.
  have hsqrt : Tendsto (fun t : ℝ => √(-t)) (𝓝[<] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => √(-t)) (𝓝 0) (𝓝 √(-0)) :=
        (Real.continuous_sqrt.comp continuous_neg).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      exact (Real.sqrt_pos.2 (neg_pos.2 ht)).ne'
  have h := ((tendsto_impactParameterTransform_sub_div_sq h₁ h₃).comp hsqrt).neg
  rw [neg_smul, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  have hsq : √(-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.2 ht.le)
  simp only [Function.comp_apply, slope_def_module, sub_zero, neg_zero, Real.sqrt_zero, hsq,
    inv_neg, neg_smul, neg_neg]

/-- **The slope theorem.** For a real radial profile `f` whose zeroth and second moments exist,
with `M₀ ≠ 0`, the coherent cross section `F(√(-t))²` has logarithmic `t`-slope
`B = ⟨b²⟩ / 2 = (M₂ / M₀) / 2` at `t = 0`, taken from the physical side `t ≤ 0`: near the forward
direction `dσ/dt ∝ e^{B t}` with `B` one half of the mean square impact parameter. -/
theorem hasDerivWithinAt_log_sq_impactParameterTransform {f : ℝ → ℝ}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0))
    (h₃ : IntegrableOn (fun b => b ^ 3 • f b) (Ioi 0)) (h₀ : impactParameterMoment 0 f ≠ 0) :
    HasDerivWithinAt (fun t => Real.log (impactParameterTransform f √(-t) ^ 2))
      (impactParameterMoment 2 f / impactParameterMoment 0 f / 2) (Iic 0) 0 := by
  have hF0 : impactParameterTransform f √(-0) = impactParameterMoment 0 f := by
    simp
  have h := ((hasDerivWithinAt_impactParameterTransform_sqrt_neg h₁ h₃).pow 2).log
    (by simp only [Pi.pow_apply, hF0]; exact pow_ne_zero 2 h₀)
  convert h using 1
  simp only [Pi.pow_apply, hF0, smul_eq_mul]
  field_simp
  ring

end EpsilonEridani.QFT.Scattering.Diffractive
