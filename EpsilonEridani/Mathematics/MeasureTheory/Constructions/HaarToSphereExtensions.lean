/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial integrals outside a ball

Mathlib's `MeasureTheory.integral_fun_norm_addHaar` integrates a radial function `f ‖x‖` over a
finite-dimensional normed space `E` with an additive Haar measure `μ` in polar coordinates. This
module records its tail form, over the separations beyond a radius `R ≥ 0`:

  `∫ x in {x | R < ‖x‖}, f ‖x‖ ∂μ =`
    `dim E • μ.real (ball 0 1) • ∫ y in Ioi R, y ^ (dim E - 1) • f y`

(`MeasureTheory.setIntegral_lt_norm_fun_norm_addHaar`), and its specialisation to the Euclidean
plane, where the prefactor is the circumference `2π` of the unit circle
(`MeasureTheory.setIntegral_lt_norm_fun_norm_fin_two`).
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
  have hind : {x : E | R < ‖x‖}.indicator (fun x ↦ f ‖x‖) = fun x ↦ (Ioi R).indicator f ‖x‖ := by
    ext x
    by_cases h : R < ‖x‖ <;> simp [h]
  have hradial : ∀ y : ℝ, y ^ (Module.finrank ℝ E - 1) • (Ioi R).indicator f y =
      (Ioi R).indicator (fun y ↦ y ^ (Module.finrank ℝ E - 1) • f y) y := fun y ↦ by
    by_cases h : R < y <;> simp [h]
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm), hind,
    integral_fun_norm_addHaar μ]
  simp only [hradial]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR]

/-- **Polar coordinates outside a disc in the plane.** The integral of a radial function `f ‖x‖`
over the points `x` of the Euclidean plane with `R < ‖x‖`, for `R ≥ 0`, is `2π` times the radial
integral `∫ r in Ioi R, r • f r`. -/
theorem setIntegral_lt_norm_fun_norm_fin_two (f : ℝ → F) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖}, f ‖x‖ = (2 * π) • ∫ r in Ioi R, r • f r := by
  rw [setIntegral_lt_norm_fun_norm_addHaar volume f hR, finrank_euclideanSpace_fin,
    measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal pi_pos.le]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, Nat.add_one_sub_one]
  simp only [pow_one]

end MeasureTheory
