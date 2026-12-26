/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Division of a constant by a real variable pulls null sets back to null sets

Mathlib's `MeasureTheory.Measure.quasiMeasurePreserving_smul` says that multiplication by a nonzero
constant pulls null sets of an additive Haar measure back to null sets. The same holds for the map
`z ↦ c / z` on `ℝ`, which is its own inverse away from `0` and differentiable there.

## Main results

* `MeasureTheory.Measure.quasiMeasurePreserving_div_left₀`: for `c ≠ 0` the map `z ↦ c / z` is
  quasi-measure-preserving for every additive Haar measure on `ℝ`.
-/

public section

open Set

namespace MeasureTheory.Measure

/-- For `c ≠ 0`, the map `z ↦ c / z` on `ℝ` pulls null sets of an additive Haar measure back to
null sets. This is the analogue for multiplication on `ℝ` of the statement for groups,
`MeasureTheory.quasiMeasurePreserving_div_left`. -/
theorem quasiMeasurePreserving_div_left₀ (μ : Measure ℝ) [μ.IsAddHaarMeasure] {c : ℝ}
    (hc : c ≠ 0) : QuasiMeasurePreserving (fun z : ℝ => c / z) μ μ := by
  have hm : Measurable fun z : ℝ => c / z := by fun_prop
  refine ⟨hm.aemeasurable, AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [map_apply hm hs]
  -- Away from `0`, the preimage of `s` is the image of `s \ {0}` under the same map.
  have hd : DifferentiableOn ℝ (fun z : ℝ => c / z) (s \ {0}) := fun z hz =>
    ((differentiableAt_const c).div differentiableAt_id hz.2).differentiableWithinAt
  refine measure_mono_null (t := {0} ∪ (fun z => c / z) '' (s \ {0})) (fun z hz => ?_)
    (measure_union_null (measure_singleton 0)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd
        (measure_mono_null sdiff_subset h0)))
  rcases eq_or_ne z 0 with rfl | hz0
  · exact Or.inl rfl
  · exact Or.inr ⟨c / z, ⟨hz, div_ne_zero hc hz0⟩, div_div_cancel₀ hc⟩

end MeasureTheory.Measure
