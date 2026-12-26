/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Extensions of measures with a density

* `MeasureTheory.restrict_withDensity₀`: Mathlib's `restrict_withDensity` for null-measurable sets.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The restriction to a null-measurable set of a measure with a density is the restricted measure
with the same density, for any measure `μ`. Mathlib has this for measurable sets
(`restrict_withDensity`) and, when `μ` is s-finite, for all sets (`restrict_withDensity'`). -/
theorem restrict_withDensity₀ {s : Set α} (hs : NullMeasurableSet s μ) (f : α → ℝ≥0∞) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  have h := hs.toMeasurable_ae_eq
  rw [← Measure.restrict_congr_set h,
    ← Measure.restrict_congr_set (withDensity_absolutelyContinuous μ f h),
    restrict_withDensity (measurableSet_toMeasurable μ s)]

end MeasureTheory
