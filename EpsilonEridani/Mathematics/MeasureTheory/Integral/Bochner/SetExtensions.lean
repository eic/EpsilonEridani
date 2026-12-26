/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Set integrals outside two concentric balls

The integrals of a function over the points of norm greater than `r` and greater than `R ≥ r` differ
by its integral over the shell `r < ‖x‖ ≤ R`
(`MeasureTheory.setIntegral_lt_norm_sub_setIntegral_lt_norm`). It is used to compare integrals over
the transverse plane with two different minimum separations.
-/

public section

namespace MeasureTheory

/-- For `r ≤ R`, the integral over the points with `r < ‖x‖` exceeds the integral over those with
`R < ‖x‖` by the integral over the shell `r < ‖x‖ ≤ R`. -/
theorem setIntegral_lt_norm_sub_setIntegral_lt_norm {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f : E → F} {r R : ℝ} (hrR : r ≤ R) (hf : IntegrableOn f {x | r < ‖x‖} μ) :
    (∫ x in {x | r < ‖x‖}, f x ∂μ) - ∫ x in {x | R < ‖x‖}, f x ∂μ =
      ∫ x in {x | r < ‖x‖ ∧ ‖x‖ ≤ R}, f x ∂μ := by
  rw [← setIntegral_sdiff (measurableSet_lt measurable_const measurable_norm) hf
    fun _ hx ↦ hrR.trans_lt hx]
  congr 2
  ext x
  simp

end MeasureTheory
