/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Prod

import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Circle averages of odd and of measurable functions, and polar integration

This module supplies three facts about Mathlib's `Real.circleAverage` that Mathlib does not state:
the circle average of a function that is odd about the centre on the circle vanishes, the
circle average of a strongly measurable function is strongly measurable in the radius, and the
integral of an integrable function over the plane, or over a closed disc, is the radial integral
of `2 π r` times its circle average at radius `r`. They are consumed by the transverse circle
average of `EpsilonEridani.Particles.Parton.GTMD.CircleAverage`, which carries them to the
azimuthal average of a vector-argument TMD: the first is why that average annihilates azimuthally
odd amplitudes, the second why it is measurable in the transverse-momentum magnitude, and the
third why the radial Jacobian `2 π k_T` of the transverse-momentum integral is exactly the
circle measure.

The polar formula is the circle-average form of TauCeti's polar Fubini theorem
`MeasureTheory.Integrable.integral_eq_integral_circleMap`, whose angular integral over `[-π, π]`
is `2 π` times the circle average by periodicity.

## Main results

* `Real.circleAverage_comp_pointReflection`: reflecting the function through the centre does not
  change its circle average.
* `Real.circleAverage_eq_zero_of_odd_on_circle`: the circle average about `c` of a function
  that is odd about `c` on the circle vanishes.
* `MeasureTheory.StronglyMeasurable.circleAverage`: the circle average of a strongly measurable
  function is strongly measurable as a function of the radius.
* `MeasureTheory.Integrable.integral_eq_integral_circleAverage`: the integral of an integrable
  function over the plane is `∫_{r > 0} 2 π r · circleAverage f c r`.
* `MeasureTheory.IntegrableOn.setIntegral_closedBall_eq_integral_circleAverage`: the integral of
  a function integrable on the closed disc of radius `R` about `c` is
  `∫_{0 ≤ r ≤ R} 2 π r · circleAverage f c r`.
-/

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Real

/-- Composing with the point reflection through the centre, `z ↦ 2 * c - z`, does not change
    the circle average about `c`. -/
theorem circleAverage_comp_pointReflection {f : ℂ → E} {c : ℂ} {R : ℝ} :
    circleAverage (fun z => f (2 * c - z)) c R = circleAverage f c R := by
  -- Pointwise, the reflected circle of radius `R` is the circle of radius `-R`.
  have h : ∀ θ, 2 * c - circleMap c R θ = circleMap c (-R) θ := fun θ => by
    simp only [circleMap]
    push_cast
    ring
  rw [← circleAverage_neg_radius (R := R) (f := f), circleAverage_def, circleAverage_def]
  simp only [h]

/-- The circle average about `c` of a function that is odd about `c` on the circle of radius `|R|`
    — `f (2 * c - z) = -f z` there — vanishes. -/
theorem circleAverage_eq_zero_of_odd_on_circle {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : ∀ z ∈ Metric.sphere c |R|, f (2 * c - z) = -f z) :
    circleAverage f c R = 0 := by
  -- Reflection through `c` fixes the average and negates the function, so the average equals
  -- its own negative.
  have h : circleAverage f c R = -circleAverage f c R := calc
    circleAverage f c R = circleAverage (fun z => f (2 * c - z)) c R :=
      circleAverage_comp_pointReflection.symm
    _ = circleAverage (fun z => -f z) c R := circleAverage_congr_sphere fun z hz => hf z hz
    _ = -circleAverage f c R := by
      simpa using circleAverage_fun_smul (a := (-1 : ℝ)) (f := f) (c := c) (R := R)
  -- Adding the two sides gives `2 • circleAverage f c R = 0`; halving recovers the claim.
  have h2 : (2 : ℝ) • circleAverage f c R = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  simpa using h2

end Real

/-- The circle average of a strongly measurable function is strongly measurable as a function of
    the radius. -/
@[fun_prop]
theorem MeasureTheory.StronglyMeasurable.circleAverage {f : ℂ → E} (hf : StronglyMeasurable f)
    (c : ℂ) : StronglyMeasurable (Real.circleAverage f c) := by
  -- The average is `(2π)⁻¹` times the parametric integral over the angle of the jointly
  -- strongly measurable `(R, θ) ↦ f (circleMap c R θ)`.
  have heq : Real.circleAverage f c =
      fun R => (2 * Real.pi)⁻¹ • ∫ θ in Set.Ioc 0 (2 * Real.pi), f (circleMap c R θ) :=
    funext fun R => by
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [heq]
  exact ((hf.comp_measurable (Real.circleMap.continuous (c := c)).measurable).integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 (2 * Real.pi)))).const_smul _

/-- **Polar integration in terms of circle averages.** The integral of an integrable function over
    the plane is the radial integral of `2 π r` times its circle average about any centre `c`.
    Integrability on the plane is needed: it is what makes the angular slices integrable for
    almost every radius, and the circle average is `0` on the others. -/
theorem MeasureTheory.Integrable.integral_eq_integral_circleAverage {f : ℂ → E}
    (hf : Integrable f) (c : ℂ) :
    ∫ z, f z = ∫ r in Set.Ioi (0 : ℝ), (2 * Real.pi * r) • Real.circleAverage f c r := by
  rw [hf.integral_eq_integral_circleMap c]
  congr 1 with r
  -- The angular integral over `[-π, π]` is the one over `[0, 2π]` shifted by `-π`.
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap c r θ)), zero_add,
    show 2 * Real.pi + -Real.pi = Real.pi by ring, smul_smul]
  congr 1
  field_simp

/-- **Polar integration over a closed disc in terms of circle averages.** The integral of a
    function integrable on the closed disc of radius `R` about `c` is the integral over
    `0 ≤ r ≤ R` of `2 π r` times its circle average about `c`. For `R < 0` both sides vanish. -/
theorem MeasureTheory.IntegrableOn.setIntegral_closedBall_eq_integral_circleAverage {f : ℂ → E}
    {c : ℂ} {R : ℝ} (hf : IntegrableOn f (Metric.closedBall c R)) :
    ∫ z in Metric.closedBall c R, f z =
      ∫ r in Set.Icc 0 R, (2 * Real.pi * r) • Real.circleAverage f c r := by
  -- Apply the plane formula to the extension of `f` by zero, whose circle average at radius
  -- `r > 0` is that of `f` for `r ≤ R` and `0` for `r > R`.
  rw [← integral_indicator measurableSet_closedBall,
    (hf.integrable_indicator measurableSet_closedBall).integral_eq_integral_circleAverage c,
    integral_Icc_eq_integral_Ioc, ← Set.Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : |r| = r := abs_of_pos hr
  by_cases hrR : r ≤ R
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hrR)]
    congr 1
    refine Real.circleAverage_congr_sphere fun z hz => Set.indicator_of_mem ?_ f
    rw [Metric.mem_sphere, hr] at hz
    exact Metric.mem_closedBall.mpr (hz.trans_le hrR)
  · rw [Set.indicator_of_notMem (by simpa using hrR),
      Real.circleAverage_congr_sphere (f₂ := fun _ => (0 : E))
        fun z hz => Set.indicator_of_notMem ?_ f]
    · simp [Real.circleAverage_def]
    rw [Metric.mem_sphere, hr] at hz
    rw [Metric.mem_closedBall, hz]
    exact hrR
