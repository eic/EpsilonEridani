/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# First marginals of rescaled product measures

This file extends `Mathlib.MeasureTheory.Measure.Prod` with the fact that the first marginal
`Measure.fst` commutes with scalar multiplication, which is what lets a conditioning constant
be pulled out of the first marginal of a conditioned measure. For the first marginal of the
part of a product measure carried by a measurable set, see
`MeasureTheory.Measure.map_fst_restrict_prod_eq_withDensity` in
`TauCeti.MeasureTheory.Measure.Prod`.

## Main results

* `MeasureTheory.Measure.fst_smul`: the first marginal commutes with scalar multiplication.
-/

public section

namespace MeasureTheory.Measure

open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first marginal of a scalar multiple of a measure is the scalar multiple of its first
marginal. -/
@[simp]
theorem fst_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    (ρ : Measure (α × β)) : (c • ρ).fst = c • ρ.fst := by
  unfold fst
  exact Measure.map_smul c measurable_fst.aemeasurable

end MeasureTheory.Measure
