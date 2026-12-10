/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Transform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The forward slope of the impact-parameter transform

The coherent diffractive amplitude at momentum transfer `t = -Δ²` is the impact-parameter transform
`F(Δ) = 2π ∫₀^∞ K(Δ, b) b f(b) db` of the target's radial profile `f`
(`EpsilonEridani.QFT.Scattering.Diffractive.ImpactParameter.Transform`), with moments
`Mₙ = 2π ∫₀^∞ bⁿ⁺¹ f(b) db`, and the coherent cross section `dσ/dt` is proportional to its squared
modulus `‖F(√(-t))‖²`.

This file proves that the forward slope of the transform is fixed by the second moment alone:

* `tendsto_impactParameterTransform_sub_div_sq`: `F(Δ) = M₀ - (Δ² / 4) M₂ + o(Δ²)`, the
  integrated form of the expansion `K(Δ, b) = 1 - (Δ b)² / 4 + O((Δ b)⁴)`;
* `hasDerivWithinAt_impactParameterTransform_sqrt_neg`: as a function of `t ≤ 0`, the amplitude
  `F(√(-t))` has derivative `M₂ / 4` at `t = 0` from the physical side;
* `hasDerivWithinAt_log_norm_sq_impactParameterTransform_sqrt_neg`: the slope theorem — for a
  profile valued in a real inner product space (for example a complex amplitude) with `M₀ ≠ 0`,
  the logarithmic `t`-slope of `‖F(√(-t))‖²` at `t = 0` is `B = ⟪M₀, M₂⟫ / (2 ‖M₀‖²)`;
* `hasDerivWithinAt_log_sq_impactParameterTransform_sqrt_neg`: its real case, `B = (M₂ / M₀) / 2`,
  one half of the mean square impact parameter `⟨b²⟩` when `f ≥ 0`. The amplitude contributes
  `M₂ / (4 M₀)`, from the coefficient `1 / 4` of the kernel's expansion, and squaring doubles it.

The hypotheses are exactly that `M₀` and `M₂` exist: `b f(b)` and `b³ f(b)` are integrable on
`(0, ∞)`. The limit is taken under the integral sign by dominated convergence, with the domination
`|K(Δ, b) - 1| / Δ² ≤ b² / 4` of `abs_impactParameterKernel_sub_one_div_sq_le`.

## References

* H. Kowalski, L. Motyka and G. Watt, *Exclusive diffractive processes at HERA within the dipole
  picture*, Phys. Rev. D **74** (2006) 074016, §2.
* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Real

namespace EpsilonEridani.QFT.Scattering.Diffractive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
      congr 1
      ring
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
    simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hΔ2, abs_of_pos hb]
    calc |impactParameterKernel Δ b - 1| / Δ ^ 2 * (b * ‖f b‖)
        ≤ b ^ 2 / 4 * (b * ‖f b‖) := by
          gcongr ?_ * _
          exact abs_impactParameterKernel_sub_one_div_sq_le Δ b hΔ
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
    · exact ((Real.continuous_sqrt.comp continuous_neg).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      exact (Real.sqrt_pos.2 (neg_pos.2 ht)).ne'
  have h := ((tendsto_impactParameterTransform_sub_div_sq h₁ h₃).comp hsqrt).neg
  rw [neg_smul, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  have hsq : √(-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.2 ht.le)
  simp only [Function.comp_apply, slope_def_module, sub_zero, neg_zero, Real.sqrt_zero, hsq,
    inv_neg, neg_smul, neg_neg]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The slope theorem.** For a radial profile `f` valued in a real inner product space (for
example a complex amplitude) whose zeroth and second moments exist, with `M₀ ≠ 0`, the squared
modulus `‖F(√(-t))‖²` of the amplitude, to which the coherent cross section is proportional, has
logarithmic `t`-slope `B = ⟪M₀, M₂⟫ / (2 ‖M₀‖²)` at `t = 0`, taken from the physical side `t ≤ 0`.
That is, `log ‖F(√(-t))‖² = log ‖M₀‖² + B t + o(t)` as `t → 0⁻`, so `B` is the slope at `t = 0` of
an exponential fit `dσ/dt ∝ e^{B t}`. -/
theorem hasDerivWithinAt_log_norm_sq_impactParameterTransform_sqrt_neg {f : ℝ → V}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0))
    (h₃ : IntegrableOn (fun b => b ^ 3 • f b) (Ioi 0)) (h₀ : impactParameterMoment 0 f ≠ 0) :
    HasDerivWithinAt (fun t => Real.log (‖impactParameterTransform f √(-t)‖ ^ 2))
      (⟪impactParameterMoment 0 f, impactParameterMoment 2 f⟫_ℝ /
        (2 * ‖impactParameterMoment 0 f‖ ^ 2)) (Iic 0) 0 := by
  have hF0 : impactParameterTransform f √(-0) = impactParameterMoment 0 f := by
    simp
  have h := (hasDerivWithinAt_impactParameterTransform_sqrt_neg h₁ h₃).norm_sq.log
    (by simpa only [hF0] using pow_ne_zero 2 (norm_ne_zero_iff.2 h₀))
  convert h using 1
  simp only [hF0, real_inner_smul_right]
  field_simp
  ring

end InnerProductSpace

/-- **The slope theorem for a real profile.** For a real radial profile `f` whose zeroth and second
moments exist, with `M₀ ≠ 0`, the squared amplitude `F(√(-t))²` has logarithmic `t`-slope
`B = (M₂ / M₀) / 2` at `t = 0`, taken from the physical side `t ≤ 0`: one half of the normalised
second moment `M₂ / M₀`, which is the mean square impact parameter `⟨b²⟩` when `f ≥ 0`. That is,
`log F(√(-t))² = log M₀² + B t + o(t)` as `t → 0⁻`, so `B` is the slope at `t = 0` of an
exponential fit `dσ/dt ∝ e^{B t}`. -/
theorem hasDerivWithinAt_log_sq_impactParameterTransform_sqrt_neg {f : ℝ → ℝ}
    (h₁ : IntegrableOn (fun b => b • f b) (Ioi 0))
    (h₃ : IntegrableOn (fun b => b ^ 3 • f b) (Ioi 0)) (h₀ : impactParameterMoment 0 f ≠ 0) :
    HasDerivWithinAt (fun t => Real.log (impactParameterTransform f √(-t) ^ 2))
      (impactParameterMoment 2 f / impactParameterMoment 0 f / 2) (Iic 0) 0 := by
  have h := hasDerivWithinAt_log_norm_sq_impactParameterTransform_sqrt_neg h₁ h₃ h₀
  simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply] at h
  convert h using 1
  field_simp

end EpsilonEridani.QFT.Scattering.Diffractive
