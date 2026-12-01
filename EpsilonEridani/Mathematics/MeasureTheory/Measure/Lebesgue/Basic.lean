/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Restricting the Lebesgue measure to a closed interval

Mathlib computes the Lebesgue measure of a closed interval (`Real.volume_Icc`) but has no
statement about the measure *restricted* to one, which is the measure an integral over the
interval runs against. This file supplies it: on `ℝ`, the restriction of `volume` to `Icc a b`
is the zero measure exactly when the interval is empty or a single point
(`Real.volume_restrict_Icc_eq_zero_iff`). An integral over such a range therefore vanishes.
-/

@[expose] public section

open MeasureTheory Set

namespace Real

/-- The restriction of the Lebesgue measure on `ℝ` to a closed interval is the zero measure
exactly when the interval is empty or a single point. -/
theorem volume_restrict_Icc_eq_zero_iff {a b : ℝ} :
    volume.restrict (Icc a b) = 0 ↔ b ≤ a := by
  rw [Measure.restrict_eq_zero, volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]

end Real
