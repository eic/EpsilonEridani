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

A function on the real line that is singular at a point `a` is often controlled only through its
product with the weight `a - z`. The weight vanishes only at `a`, so for a measure which gives no
mass to points, measurability of the product already gives measurability of the function itself.

## Main results

* `MeasureTheory.AEStronglyMeasurable.of_mul_const_sub`: `K` is a.e.-strongly-measurable whenever
  `K z * (a - z)` is.
-/

public section

namespace MeasureTheory

/-- If `K z * (a - z)` is almost everywhere strongly measurable for a measure which gives no mass to
points, so is `K`: the weight vanishes only at `z = a`. -/
theorem AEStronglyMeasurable.of_mul_const_sub {μ : Measure ℝ} [NullSingletonClass μ] {K : ℝ → ℝ}
    {a : ℝ} (hK : AEStronglyMeasurable (fun z => K z * (a - z)) μ) : AEStronglyMeasurable K μ := by
  refine (aestronglyMeasurable_fun_smul_iff₀ (c := fun z : ℝ => a - z) (by fun_prop) ?_).1
    (by simpa only [smul_eq_mul, mul_comm] using hK)
  filter_upwards [Measure.ae_ne μ a] with z hz
  exact sub_ne_zero.2 hz.symm

end MeasureTheory
