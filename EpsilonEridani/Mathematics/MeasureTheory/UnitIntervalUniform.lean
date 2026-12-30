/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lebesgue measure on the unit interval

Lebesgue measure restricted to `[0, 1]`, `volume.restrict (Icc 0 1)`, is the source measure of a
sampler driven by one uniform variate. It is a probability measure invariant under the
reflection `u ↦ 1 - u`. Almost every point is positive, which also lets us divide a real
coordinate by a unit-interval coordinate while pulling back Lebesgue-null sets to null sets.

## Main results

* `EpsilonEridani.isProbabilityMeasure_volume_restrict_Icc_zero_one`: Lebesgue measure on
  `[0, 1]` is a probability measure (an instance).
* `EpsilonEridani.measurePreserving_one_sub_volume_restrict_Icc`: the reflection `u ↦ 1 - u`
  preserves it.
* `EpsilonEridani.ae_pos_volume_restrict_Icc_zero_one`: almost every point in `[0, 1]` is positive.
* `EpsilonEridani.quasiMeasurePreserving_div_restrict_Icc`: division is quasi-measure-preserving
  from Lebesgue measure on `ℝ × [0, 1]` to Lebesgue measure on `ℝ`.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

/-- Lebesgue measure on `[0, 1]`, the source measure of a sampler driven by one uniform variate,
is a probability measure. -/
instance isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Lebesgue measure on `[0, 1]` is invariant under the reflection `u ↦ 1 - u`. -/
theorem measurePreserving_one_sub_volume_restrict_Icc :
    MeasurePreserving (fun u : ℝ => 1 - u) (volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  simpa using (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))

/-- Almost every point of the unit interval is positive for restricted Lebesgue measure. -/
theorem ae_pos_volume_restrict_Icc_zero_one :
    ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc 0 1), 0 < y := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hy => hy.1

/-- Division pulls back Lebesgue-null sets on `ℝ` to null sets for product Lebesgue measure
on `ℝ × [0, 1]`. -/
theorem quasiMeasurePreserving_div_restrict_Icc :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 / p.2)
      (volume.prod (volume.restrict (Icc 0 1))) volume := by
  refine QuasiMeasurePreserving.prod_of_left (Measurable.aemeasurable (by fun_prop)) ?_
  filter_upwards [ae_pos_volume_restrict_Icc_zero_one] with y hy
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hy.ne')

end EpsilonEridani
