/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Lebesgue points and mean oscillation

The Lebesgue differentiation theorem
(`IsUnifLocDoublingMeasure.ae_tendsto_lintegral_closedBall_eNorm_sub_div` in TauCeti, and
`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` in Mathlib) says that almost every point
`x` is a Lebesgue point of a locally integrable `f`: the mean oscillation
`(∫⁻_{closedBall x r} ‖f - f x‖ₑ) / μ (closedBall x r)` tends to zero as `r → 0⁺`. Results whose
hypothesis is this Lebesgue-point condition at a *given* point (Fatou's theorem for Poisson
integrals, for instance) need the elementary sufficient condition proved here: every point of
continuity is a Lebesgue point, for every measure. The open-ball criterion
`EpsilonEridani.IsLebesguePoint` is invariant under measure-preserving isometry equivalences.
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

namespace EpsilonEridani

/-- The mean norm deviation from `g x` on balls centered at `x` tends to zero as the radius
tends to zero from above. The totalized Bochner average is zero when the deviation is
nonintegrable on a ball. When the deviation is integrable on sufficiently small balls of
positive finite measure, this is the usual Lebesgue-point criterion. -/
def IsLebesguePoint {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    (μ : Measure A) (g : A → F) (x : A) : Prop :=
  Tendsto (fun r => ⨍ b in ball x r, ‖g b - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0)

/-- The open-ball mean-deviation criterion for a Lebesgue point. -/
theorem isLebesguePoint_iff {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    {μ : Measure A} {g : A → F} {x : A} :
    IsLebesguePoint μ g x ↔
      Tendsto (fun r => ⨍ b in ball x r, ‖g b - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A point of continuity is a Lebesgue point for every measure. -/
theorem isLebesguePoint_of_continuousAt {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    {μ : Measure A} {g : A → F} {x : A} (hg : ContinuousAt g x) :
    IsLebesguePoint μ g x := by
  have hnorm : ContinuousAt (fun y => ‖g y - g x‖) x :=
    (hg.sub continuousAt_const).norm
  exact isLebesguePoint_iff.mpr (by
    simpa only [sub_self, norm_zero, sub_zero, norm_norm] using
      hnorm.tendsto_setAverage_ball_norm_sub μ)

/-- A measure-preserving isometry equivalence preserves the Lebesgue-point condition
under pullback. -/
theorem isLebesguePoint_comp_isometryEquiv_iff {A B F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [PseudoMetricSpace B] [MeasurableSpace B] [BorelSpace B] [SeminormedAddCommGroup F]
    {μ : Measure A} {ν : Measure B} (e : A ≃ᵢ B) (he : MeasurePreserving e μ ν)
    (g : B → F) (x : A) :
    IsLebesguePoint μ (g ∘ e) x ↔ IsLebesguePoint ν g (e x) := by
  let m := e.toHomeomorph.toMeasurableEquiv
  have hm : μ.map m = (1 : ℝ≥0∞) • ν := by
    simpa only [m, Homeomorph.toMeasurableEquiv_coe, IsometryEquiv.coe_toHomeomorph, one_smul]
      using he.map_eq
  have havg (r : ℝ) :
      (⨍ y in ball x r, ‖g (e y) - g (e x)‖ ∂μ) =
        ⨍ y in ball (e x) r, ‖g y - g (e x)‖ ∂ν := by
    simpa only [m, Homeomorph.toMeasurableEquiv_coe, IsometryEquiv.coe_toHomeomorph,
      e.isometry.preimage_ball] using
      TauCeti.setAverage_comp_preimage_of_map_eq_smul hm one_ne_zero ENNReal.one_ne_top
        (fun y => ‖g y - g (e x)‖) (ball (e x) r)
  simp only [IsLebesguePoint, Function.comp_apply, havg]

end EpsilonEridani
