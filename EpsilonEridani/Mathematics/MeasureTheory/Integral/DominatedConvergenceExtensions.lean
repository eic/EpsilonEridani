/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Consequences of dominated convergence

## Uniform continuity of a parametric integral

If the integrand `F x a` is uniformly continuous in the parameter `x` for almost every `a`, and is
dominated by an integrable function of `a` alone, then `x ↦ ∫ F x a` is uniformly continuous
(`MeasureTheory.uniformContinuous_of_dominated`). This is the uniform counterpart of
`MeasureTheory.continuous_of_dominated`; the modulus of continuity of `F · a` may depend on `a`.

## The second-order limit of a cosine integral

For a measurable `f` and a signed weight `ρ` with finite second moment `∫ f² ρ`, the integral
`∫ (1 - cos (u f)) ρ` vanishes to second order at `u = 0`:

`(∫ (1 - cos (u f)) ρ) / u² → (∫ f² ρ) / 2` as `u → 0`, `u ≠ 0`
(`MeasureTheory.tendsto_integral_one_sub_cos_mul_mul_div_sq`).

Neither integrability nor measurability of `ρ` itself is assumed: the integrand
`(1 - cos (u f)) ρ / u² = f² sinc² (u f / 2) ρ / 2` is dominated by `f² |ρ| / 2` through
`|sinc| ≤ 1`, so the limit follows from dominated convergence. Applied to a cosine (Fourier)
transform `u ↦ ∫ cos (u f) ρ` with `ρ` integrable, it gives the second-order Taylor coefficient of
the transform at `u = 0` directly as a limit; the lemma itself needs integrability of `f² ρ`
only.

## Positive tails of a positive interval integral

The primitive `c ↦ ∫_c^b f` is continuous (`intervalIntegral.continuousOn_primitive_interval_left`,
proved by dominated convergence), so if `∫_a^b f > 0` with `a ≤ b`, then `∫_c^b f > 0` for some
`c` strictly between `a` and `b`
(`intervalIntegral.exists_mem_Ioo_integral_pos_of_integral_pos`). This moves positive mass off the
left endpoint, as needed when a lower bound is taken uniformly over a neighbourhood of that
endpoint.
-/

public section

open Filter Real
open scoped Topology Uniformity

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f ρ : α → ℝ}

/-- For a weight `ρ` with finite second moment `∫ f² ρ`, the integral `∫ (1 - cos (u f)) ρ` is
`u² (∫ f² ρ) / 2 + o(u²)` as `u → 0`. -/
theorem tendsto_integral_one_sub_cos_mul_mul_div_sq (hf : AEStronglyMeasurable f μ)
    (hmom : Integrable (fun a => f a ^ 2 * ρ a) μ) :
    Tendsto (fun u : ℝ => (∫ a, (1 - cos (u * f a)) * ρ a ∂μ) / u ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ a, f a ^ 2 * ρ a ∂μ) / 2)) := by
  -- The quotient as a single integral, `∫ f² sinc² (u f / 2) ρ / 2`, continuous at `u = 0`.
  set G : ℝ → ℝ := fun u => ∫ a, f a ^ 2 * sinc (u * f a / 2) ^ 2 / 2 * ρ a ∂μ with hG
  have hG0 : G 0 = (∫ a, f a ^ 2 * ρ a ∂μ) / 2 := by
    rw [hG, ← integral_div]
    simp only [zero_div, zero_mul, sinc_zero, one_pow, mul_one]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  have hGcont : ContinuousAt G 0 := by
    refine continuousAt_of_dominated (bound := fun a => ‖f a ^ 2 * ρ a‖ / 2)
      (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ae_of_all _ fun a => ?_)
      (hmom.norm.div_const _) (ae_of_all _ fun a => ?_)
    · -- The integrand is `sinc² (u f / 2) / 2` times the integrable `f² ρ`.
      have hs : AEStronglyMeasurable (fun a => sinc (u * f a / 2) ^ 2 / 2) μ := by
        have hm : AEStronglyMeasurable (fun a => u * f a / 2) μ := by fun_prop
        have := continuous_sinc.comp_aestronglyMeasurable hm
        fun_prop
      exact (hs.mul hmom.1).congr (ae_of_all _ fun a => by simp only [Pi.mul_apply]; ring)
    · -- `sinc² ≤ 1` (from `Real.abs_sinc_le_one`) bounds the integrand by `f² |ρ| / 2`.
      simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, sq_abs, abs_two]
      rw [div_mul_eq_mul_div]
      gcongr
      exact mul_le_of_le_one_right (sq_nonneg _)
        ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _))
    · exact ((continuous_sinc.comp (continuous_id.mul continuous_const |>.div_const 2)).pow 2
        |>.const_mul _ |>.div_const 2 |>.mul continuous_const).continuousAt
  rw [← hG0]
  refine (hGcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [hG, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  -- `1 - cos (u f) = ((u f)² / 2) sinc² (u f / 2)`, by TauCeti's
  -- `Real.one_sub_cos_eq_sq_div_two_mul_sinc_sq`.
  simp only [one_sub_cos_eq_sq_div_two_mul_sinc_sq]
  field_simp

/-- **Uniform continuity under the integral sign.** If `F x a` is dominated by an integrable
function of `a`, and is uniformly continuous in `x` for almost every `a`, then the integral
`∫ F x a ∂μ` is uniformly continuous in `x`. -/
theorem uniformContinuous_of_dominated {X E : Type*} [UniformSpace X] [IsCountablyGenerated (𝓤 X)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → α → E} {bound : α → ℝ}
    (hF_meas : ∀ x, AEStronglyMeasurable (F x) μ) (h_bound : ∀ x, ∀ᵐ a ∂μ, ‖F x a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ) (h_unif : ∀ᵐ a ∂μ, UniformContinuous fun x ↦ F x a) :
    UniformContinuous fun x ↦ ∫ a, F x a ∂μ := by
  have hint (x : X) : Integrable (F x) μ := bound_integrable.mono' (hF_meas x) (h_bound x)
  have key : Tendsto (fun p : X × X ↦ ∫ a, (F p.1 a - F p.2 a) ∂μ) (𝓤 X) (𝓝 (∫ _, (0 : E) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a ↦ bound a + bound a)
      (Eventually.of_forall fun p ↦ (hF_meas _).sub (hF_meas _)) (Eventually.of_forall fun p ↦ ?_)
      (bound_integrable.add bound_integrable) ?_
    · filter_upwards [h_bound p.1, h_bound p.2] with a h₁ h₂
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    · filter_upwards [h_unif] with a ha
      have := tendsto_uniformity_iff_dist_tendsto_zero.1 ha
      simpa only [dist_eq_norm, ← tendsto_zero_iff_norm_tendsto_zero] using this
  refine tendsto_uniformity_iff_dist_tendsto_zero.2 ?_
  simp only [dist_eq_norm, ← integral_sub (hint _) (hint _)]
  simpa using key.norm

end MeasureTheory

namespace intervalIntegral

open MeasureTheory Set

/-- If `∫_a^b f > 0` with `a ≤ b`, then some `c ∈ (a, b)` still has `∫_c^b f > 0`. -/
theorem exists_mem_Ioo_integral_pos_of_integral_pos {μ : Measure ℝ} [NullSingletonClass μ]
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f μ a b)
    (h : 0 < ∫ x in a..b, f x ∂μ) :
    ∃ c ∈ Ioo a b, 0 < ∫ x in c..b, f x ∂μ := by
  rcases hab.lt_or_eq with hab | rfl
  · have hcont := continuousOn_primitive_interval_left ((intervalIntegrable_iff' (μ := μ)).1 hf)
    rw [uIcc_of_le hab.le] at hcont
    have ht := (hcont a (left_mem_Icc.2 hab.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
    exact (Eventually.and (Ioo_mem_nhdsGT hab) (ht.eventually (lt_mem_nhds h))).exists
  · rw [integral_same] at h
    exact absurd h (lt_irrefl 0)

end intervalIntegral
