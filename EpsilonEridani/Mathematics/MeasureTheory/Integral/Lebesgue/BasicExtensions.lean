/-
Copyright (c) 2027 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Normalizing a density by its lower integral

A density of finite mass is recovered almost everywhere by multiplying the normalized
density by its mass. This includes the case of zero total mass.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Multiplying a normalized density by its finite mass recovers the original density
almost everywhere, including when the mass is zero. -/
theorem ae_mul_div_lintegral_of_ne_top {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (htop : ∫⁻ y, f y ∂μ ≠ ∞) :
    (fun y => (∫⁻ z, f z ∂μ) * (f y / ∫⁻ z, f z ∂μ)) =ᵐ[μ] f := by
  by_cases h0 : ∫⁻ z, f z ∂μ = 0
  · filter_upwards [(lintegral_eq_zero_iff' hf).1 h0] with y hy
    simpa [h0] using hy.symm
  · exact .of_forall fun y => ENNReal.mul_div_cancel h0 htop

end EpsilonEridani
