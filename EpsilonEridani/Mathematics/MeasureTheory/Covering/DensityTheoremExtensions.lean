/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Points of continuity are Lebesgue points

The Lebesgue differentiation theorem
(`IsUnifLocDoublingMeasure.ae_tendsto_lintegral_closedBall_eNorm_sub_div` in TauCeti, and
`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` in Mathlib) says that almost every point
`x` is a Lebesgue point of a locally integrable `f`: the mean oscillation
`(∫⁻_{closedBall x r} ‖f - f x‖ₑ) / μ (closedBall x r)` tends to zero as `r → 0⁺`. Results whose
hypothesis is this Lebesgue-point condition at a *given* point (Fatou's theorem for Poisson
integrals, for instance) need the elementary sufficient condition proved here: every point of
continuity is a Lebesgue point, for every measure.
-/

public section

open Filter Metric MeasureTheory
open scoped ENNReal Topology

/-- **A point of continuity is a Lebesgue point.** If `f` is continuous at `x`, the mean
oscillation `(∫⁻_{closedBall x r} ‖f y - f x‖ₑ) / μ (closedBall x r)` tends to zero as
`r → 0⁺`, for every measure `μ`. -/
theorem ContinuousAt.tendsto_lintegral_closedBall_eNorm_sub_div {α E : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [SeminormedAddCommGroup E]
    (μ : Measure α) {f : α → E} {x : α} (hf : ContinuousAt f x) :
    Tendsto (fun r => (∫⁻ y in closedBall x r, ‖f y - f x‖ₑ ∂μ) / μ (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  -- Near `x` the oscillation `‖f y - f x‖ₑ` is at most `δ`.
  have hosc : Tendsto (fun y => ‖f y - f x‖ₑ) (𝓝 x) (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_eNorm.tendsto _).comp (tendsto_sub_nhds_zero_iff.2 hf)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hosc.eventually (Iic_mem_nhds hδ))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in closedBall x r, ‖f y - f x‖ₑ ∂μ ≤ ∫⁻ _ in closedBall x r, δ ∂μ :=
        setLIntegral_mono measurable_const fun y hy =>
          hball ((mem_closedBall.1 hy).trans_lt hr.2)
    _ = δ * μ (closedBall x r) := setLIntegral_const _ _
