/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exhausting a space by balls

For an integrable function `f` on a pseudometric space, the integrals of `f` over the balls
`ball x R` converge to the integral of `f` over the whole space as `R → ∞`
(`MeasureTheory.tendsto_setIntegral_ball_of_integrable`). This removes a radial cutoff from an
integral, for any centre, measure and Banach-space codomain.
-/

public section

open Filter Metric
open scoped Topology

namespace MeasureTheory

variable {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Removing a radial cutoff.** For an integrable function `f`, the integral over the ball
`ball x R` converges to the integral over the whole space as `R → ∞`. -/
theorem tendsto_setIntegral_ball_of_integrable {f : α → E} (x : α) (hf : Integrable f μ) :
    Tendsto (fun R => ∫ y in ball x R, f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) :=
  (aecover_ball tendsto_id).integral_tendsto_of_countably_generated hf

end MeasureTheory
