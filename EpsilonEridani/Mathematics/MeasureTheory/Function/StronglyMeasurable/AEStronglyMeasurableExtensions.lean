/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost everywhere strong measurability from a weighted function

A function on the real line that is singular at `1` is often controlled only through its product
with the weight `1 - z`. Since the weight vanishes at a single point, which is Lebesgue-null,
measurability of the product already gives measurability of the function itself.

## Main results

* `MeasureTheory.AEStronglyMeasurable.of_mul_one_sub`: `K` is a.e.-strongly-measurable wherever
  `K z * (1 - z)` is.
-/

public section

namespace MeasureTheory

/-- If `K z * (1 - z)` is almost everywhere strongly measurable on a set, so is `K`: the weight
vanishes only at `z = 1`. -/
theorem AEStronglyMeasurable.of_mul_one_sub {K : ℝ → ℝ} {s : Set ℝ}
    (hK : AEStronglyMeasurable (fun z => K z * (1 - z)) (volume.restrict s)) :
    AEStronglyMeasurable K (volume.restrict s) := by
  refine (aestronglyMeasurable_fun_smul_iff₀ (c := fun z : ℝ => 1 - z) (by fun_prop) ?_).1
    (by simpa only [smul_eq_mul, mul_comm] using hK)
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
  exact sub_ne_zero.2 hz.symm

end MeasureTheory
