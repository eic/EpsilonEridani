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

Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` treats shrinking closed balls.
The open-ball criterion here includes integrability and positive finite mass on small balls.
TauCeti's `ContinuousAt.tendsto_setAverage_ball_norm_sub` gives the mean-deviation limit at
points of continuity.
-/

public section

open Filter Metric MeasureTheory
open scoped ENNReal Topology

/-- At a point of continuity the normalized closed-ball lower integral of the norm deviation
tends to zero. See `isLebesguePoint_of_continuousAt` for the open-ball criterion with local
integrability and positive finite mass. -/
theorem ContinuousAt.tendsto_lintegral_closedBall_eNorm_sub_div {α E : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [SeminormedAddCommGroup E]
    (μ : Measure α) {f : α → E} {x : α} (hf : ContinuousAt f x) :
    Tendsto (fun r => (∫⁻ y in closedBall x r, ‖f y - f x‖ₑ ∂μ) / μ (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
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

/-- On sufficiently small balls centered at `x`, the function `g` is integrable and the balls
have positive finite measure. The mean norm deviation from `g x` on these balls tends to zero. -/
def IsLebesguePoint {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    (μ : Measure A) (g : A → F) (x : A) : Prop :=
  (∀ᶠ r in 𝓝[>] 0, IntegrableOn g (ball x r) μ ∧ 0 < μ (ball x r) ∧ μ (ball x r) < ∞) ∧
    Tendsto (fun r => ⨍ b in ball x r, ‖g b - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0)

/-- The open-ball integrability, mass, and mean-deviation conditions for a Lebesgue point. -/
theorem isLebesguePoint_iff {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    {μ : Measure A} {g : A → F} {x : A} :
    IsLebesguePoint μ g x ↔
      (∀ᶠ r in 𝓝[>] 0, IntegrableOn g (ball x r) μ ∧ 0 < μ (ball x r) ∧ μ (ball x r) < ∞) ∧
      Tendsto (fun r => ⨍ b in ball x r, ‖g b - g x‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- The Lebesgue-point condition depends on the almost-everywhere class and the value at `x`. -/
theorem isLebesguePoint_congr_ae {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    {μ : Measure A} {f g : A → F} {x : A} (h : f =ᵐ[μ] g) (hx : f x = g x) :
    IsLebesguePoint μ f x ↔ IsLebesguePoint μ g x := by
  have havg (r : ℝ) : (⨍ y in ball x r, ‖f y - f x‖ ∂μ) =
      ⨍ y in ball x r, ‖g y - g x‖ ∂μ :=
    average_congr ((ae_restrict_of_ae h).mono fun y hy => by simp only [hy, hx])
  simp only [IsLebesguePoint, integrableOn_congr_fun_ae (ae_restrict_of_ae h), havg]

/-- A point of continuity is a Lebesgue point when the function is integrable on sufficiently
small balls of positive finite measure. -/
theorem isLebesguePoint_of_continuousAt {A F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [SeminormedAddCommGroup F]
    {μ : Measure A} {g : A → F} {x : A} (hg : ContinuousAt g x)
    (hlocal : ∀ᶠ r in 𝓝[>] 0,
      IntegrableOn g (ball x r) μ ∧ 0 < μ (ball x r) ∧ μ (ball x r) < ∞) :
    IsLebesguePoint μ g x := by
  have hnorm : ContinuousAt (fun y => ‖g y - g x‖) x :=
    (hg.sub continuousAt_const).norm
  refine isLebesguePoint_iff.mpr ⟨hlocal, ?_⟩
  simpa only [sub_self, norm_zero, sub_zero, norm_norm] using
    hnorm.tendsto_setAverage_ball_norm_sub μ

/-- An isometry equivalence preserves Lebesgue points under pullback when its pushforward
measure differs by a positive finite factor. The corresponding ball averages agree. -/
theorem isLebesguePoint_comp_isometryEquiv_iff {A B F : Type*}
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [PseudoMetricSpace B] [MeasurableSpace B] [BorelSpace B] [SeminormedAddCommGroup F]
    {μ : Measure A} {ν : Measure B} {c : ℝ≥0∞}
    (e : A ≃ᵢ B) (he : μ.map e = c • ν) (hc : c ≠ 0) (hc' : c ≠ ∞)
    (g : B → F) (x : A) :
    IsLebesguePoint μ (g ∘ e) x ↔ IsLebesguePoint ν g (e x) := by
  let m := e.toHomeomorph.toMeasurableEquiv
  have hpres : MeasurePreserving m μ (c • ν) := ⟨m.measurable, he⟩
  have hmass (r : ℝ) : μ (ball x r) = c * ν (ball (e x) r) := by
    simpa only [m, Homeomorph.toMeasurableEquiv_coe, IsometryEquiv.coe_toHomeomorph,
      e.isometry.preimage_ball, smul_apply, smul_eq_mul] using
      hpres.measure_preimage (s := ball (e x) r) measurableSet_ball.nullMeasurableSet
  have hint (r : ℝ) :
      IntegrableOn (g ∘ e) (ball x r) μ ↔ IntegrableOn g (ball (e x) r) ν := by
    simpa only [m, Homeomorph.toMeasurableEquiv_coe, IsometryEquiv.coe_toHomeomorph,
      e.isometry.preimage_ball, IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc hc']
      using hpres.integrableOn_comp_preimage m.measurableEmbedding (f := g) (s := ball (e x) r)
  have havg (r : ℝ) :
      (⨍ y in ball x r, ‖g (e y) - g (e x)‖ ∂μ) =
        ⨍ y in ball (e x) r, ‖g y - g (e x)‖ ∂ν := by
    simpa only [m, Homeomorph.toMeasurableEquiv_coe, IsometryEquiv.coe_toHomeomorph,
      e.isometry.preimage_ball] using
      TauCeti.setAverage_comp_preimage_of_map_eq_smul hpres.map_eq hc hc'
        (fun y => ‖g y - g (e x)‖) (ball (e x) r)
  have hball (r : ℝ) : (0 < μ (ball x r) ∧ μ (ball x r) < ∞) ↔
      (0 < ν (ball (e x) r) ∧ ν (ball (e x) r) < ∞) := by
    rw [hmass, ENNReal.mul_pos_iff, ENNReal.mul_lt_top_iff]
    simp only [pos_iff_ne_zero, hc, ne_eq, not_false_eq_true, true_and,
      lt_top_iff_ne_top.mpr hc', false_or]
    tauto
  simp only [IsLebesguePoint, hint, hball, Function.comp_apply, havg]

end EpsilonEridani
