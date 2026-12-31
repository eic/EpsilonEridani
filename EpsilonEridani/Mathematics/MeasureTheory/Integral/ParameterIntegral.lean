/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of a parameter integral from a uniform bound

The integral of the norm of a jointly measurable function over one factor of a product is a
measurable function of the other factor, so for a finite measure on the parameter space it is
integrable as soon as it is bounded uniformly in the parameter
(`MeasureTheory.AEStronglyMeasurable.integrable_integral_norm`). This is the integrability behind
the moments of parameter integrals that are bounded by a constant, such as those of the light-cone
fold of a nucleon structure function.
-/

public section

noncomputable section

namespace MeasureTheory

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- For a finite measure on the parameter space, the integral over the other factor of the norm of a
function that is almost everywhere strongly measurable on the product is integrable if it is bounded
uniformly in the parameter. -/
theorem AEStronglyMeasurable.integrable_integral_norm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure β} [SFinite ν] {g : Ω × β → E}
    (hg : AEStronglyMeasurable g (μ.prod ν)) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ∫ z, ‖g (ω, z)‖ ∂ν ≤ C) :
    Integrable (fun ω ↦ ∫ z, ‖g (ω, z)‖ ∂ν) μ := by
  refine .of_bound hg.norm.integral_prod_right' C ?_
  filter_upwards [hC] with ω hω
  rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]

end MeasureTheory
