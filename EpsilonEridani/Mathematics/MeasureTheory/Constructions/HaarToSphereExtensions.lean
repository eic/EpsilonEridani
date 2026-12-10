/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial integrals outside a ball

Mathlib's `MeasureTheory.integral_fun_norm_addHaar` integrates a radial function `f ‖x‖` over a
finite-dimensional normed space `E` with an additive Haar measure `μ` in polar coordinates. This
module records its tail form, over the separations beyond a radius `R ≥ 0`:

  `∫ x in {x | R < ‖x‖}, f ‖x‖ ∂μ =`
    `dim E • μ.real (ball 0 1) • ∫ y in Ioi R, y ^ (dim E - 1) • f y`

(`MeasureTheory.setIntegral_lt_norm_fun_norm_addHaar`), together with the matching tail form of
the integrability criterion `MeasureTheory.integrable_fun_norm_addHaar`
(`MeasureTheory.integrableOn_lt_norm_fun_norm_addHaar`).
-/

public section

open Set Metric Real

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Polar coordinates outside a ball.** The integral of a radial function `f ‖x‖` over the
points `x` with `R < ‖x‖`, for `R ≥ 0`, is `dim E • μ.real (ball 0 1)` times the radial integral
`∫ y in Ioi R, y ^ (dim E - 1) • f y`. -/
theorem setIntegral_lt_norm_fun_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] (f : ℝ → F)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in {x : E | R < ‖x‖}, f ‖x‖ ∂μ = Module.finrank ℝ E • μ.real (ball 0 1) •
      ∫ y in Ioi R, y ^ (Module.finrank ℝ E - 1) • f y := by
  have hind : {x : E | R < ‖x‖}.indicator (fun x ↦ f ‖x‖) = fun x ↦ (Ioi R).indicator f ‖x‖ :=
    funext fun _ ↦ indicator_comp_right (s := Ioi R) (g := f) (‖·‖)
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm), hind,
    integral_fun_norm_addHaar μ, ← indicator_smul, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right hR]

/-- **Integrability in polar coordinates outside a ball.** A radial function `f ‖x‖` is
integrable over the points `x` with `R < ‖x‖`, for `R ≥ 0`, if and only if
`y ^ (dim E - 1) • f y` is integrable over `Ioi R`. -/
theorem integrableOn_lt_norm_fun_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → F}
    {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x ↦ f ‖x‖) {x : E | R < ‖x‖} μ ↔
      IntegrableOn (fun y ↦ y ^ (Module.finrank ℝ E - 1) • f y) (Ioi R) := by
  have hind : {x : E | R < ‖x‖}.indicator (fun x ↦ f ‖x‖) = fun x ↦ (Ioi R).indicator f ‖x‖ :=
    funext fun _ ↦ indicator_comp_right (s := Ioi R) (g := f) (‖·‖)
  rw [← integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm), hind,
    integrable_fun_norm_addHaar μ, ← indicator_smul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hR, IntegrableOn]

end MeasureTheory
