/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Measurability under the inversion `y ↦ x / y` of the positive half-line

The map `y ↦ x / y`, with `x > 0`, does not preserve Lebesgue measure on `(0, ∞)`, but it preserves
the multiplicative Haar measure `dy / y`, which has the same null sets. Composition with it
therefore preserves almost-everywhere strong measurability on `(0, ∞)`. The integrand
`f y * g (x / y)` of a multiplicative convolution is measurable for this reason.

## Main results

* `MeasureTheory.AEStronglyMeasurable.comp_const_div_Ioi`: `y ↦ f (x / y)` is almost everywhere
  strongly measurable on `(0, ∞)` whenever `f` is.
-/

public section

namespace MeasureTheory

open Set

/-- If `f` is almost everywhere strongly measurable on `(0, ∞)`, so is `y ↦ f (x / y)` for
`0 < x`. -/
theorem AEStronglyMeasurable.comp_const_div_Ioi {β : Type*} [TopologicalSpace β] {f : ℝ → β}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {x : ℝ} (hx : 0 < x) :
    AEStronglyMeasurable (fun y => f (x / y)) (volume.restrict (Ioi 0)) :=
  TauCeti.aestronglyMeasurable_volume_Ioi_iff_multHaar.2
    ((TauCeti.aestronglyMeasurable_volume_Ioi_iff_multHaar.1 hf).comp_measurePreserving
      (TauCeti.measurePreserving_div_left_multHaar hx))

end MeasureTheory
