/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.Sinc

/-!
# The second-order limit of a cosine integral

For a measurable `f` and a signed weight `ρ` with finite second moment `∫ f² ρ`, the integral
`∫ (1 - cos (u f)) ρ` vanishes to second order at `u = 0`:

`(∫ (1 - cos (u f)) ρ) / u² → (∫ f² ρ) / 2` as `u → 0`, `u ≠ 0`
(`MeasureTheory.tendsto_integral_one_sub_cos_mul_mul_div_sq`).

Neither integrability nor measurability of `ρ` itself is assumed: the integrand
`(1 - cos (u f)) ρ / u² = f² sinc² (u f / 2) ρ / 2` is dominated by `f² |ρ| / 2` through
`|sinc| ≤ 1`, so the limit follows from dominated convergence. Applied to a cosine (Fourier)
transform `u ↦ ∫ cos (u f) ρ` with `ρ` integrable, it gives the second-order Taylor coefficient of
the transform at `u = 0` from the second moment alone, without the lower moments that
differentiability of the transform would require.
-/

public section

open Filter Real
open scoped Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f ρ : α → ℝ}

/-- For a weight `ρ` with finite second moment `∫ f² ρ`, the integral `∫ (1 - cos (u f)) ρ` is
`u² (∫ f² ρ) / 2 + o(u²)` as `u → 0`. -/
theorem tendsto_integral_one_sub_cos_mul_mul_div_sq (hf : AEStronglyMeasurable f μ)
    (hmom : Integrable (fun a => f a ^ 2 * ρ a) μ) :
    Tendsto (fun u : ℝ => (∫ a, (1 - cos (u * f a)) * ρ a ∂μ) / u ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ a, f a ^ 2 * ρ a ∂μ) / 2)) := by
  -- The quotient as a single integral, `∫ f² sinc² (u f / 2) ρ / 2`, continuous at `u = 0`.
  set G : ℝ → ℝ := fun u => ∫ a, f a ^ 2 * sinc (u / 2 * f a) ^ 2 / 2 * ρ a ∂μ with hG
  have hG0 : G 0 = (∫ a, f a ^ 2 * ρ a ∂μ) / 2 := by
    rw [hG, ← integral_div]
    simp only [zero_div, zero_mul, sinc_zero, one_pow, mul_one]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  have hGcont : ContinuousAt G 0 := by
    refine continuousAt_of_dominated (bound := fun a => ‖f a ^ 2 * ρ a‖ / 2)
      (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ae_of_all _ fun a => ?_)
      (hmom.norm.div_const _) (ae_of_all _ fun a => ?_)
    · -- The integrand is `sinc² (u f / 2) / 2` times the integrable `f² ρ`.
      have hs : AEStronglyMeasurable (fun a => sinc (u / 2 * f a) ^ 2 / 2) μ := by
        have := continuous_sinc.comp_aestronglyMeasurable (hf.const_mul (u / 2))
        fun_prop
      exact (hs.mul hmom.1).congr (ae_of_all _ fun a => by simp only [Pi.mul_apply]; ring)
    · -- `sinc² ≤ 1` (from `Real.abs_sinc_le_one`) bounds the integrand by `f² |ρ| / 2`.
      simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, sq_abs, abs_two]
      rw [div_mul_eq_mul_div]
      gcongr
      exact mul_le_of_le_one_right (sq_nonneg _)
        ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _))
    · exact ((continuous_sinc.comp (continuous_id.div_const 2 |>.mul continuous_const)).pow 2
        |>.const_mul _ |>.div_const 2 |>.mul continuous_const).continuousAt
  rw [← hG0]
  refine (hGcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [hG, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  -- `1 - cos (u f) = 1 - cos (2 (u / 2 · f)) = 2 (u / 2 · f)² sinc² (u / 2 · f)`, by the
  -- double-angle formula `Real.cos_two_mul_eq_one_sub` with the sine written through
  -- `Real.mul_sinc`. TauCeti states this identity as `Real.one_sub_cos_eq_sq_div_two_mul_sinc_sq`,
  -- but its module redeclares `Real.mul_sinc` and `Real.analyticAt_sinc` of
  -- `EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.Sinc`, so the two modules cannot
  -- be imported into one environment.
  have h : cos (2 * (u / 2 * f a)) = 1 - 2 * (u / 2 * f a) ^ 2 * sinc (u / 2 * f a) ^ 2 := by
    rw [cos_two_mul_eq_one_sub, ← mul_sinc]
    ring
  rw [← mul_assoc, mul_div_cancel₀ u two_ne_zero] at h
  simp only [h]
  field_simp
  ring

end MeasureTheory
