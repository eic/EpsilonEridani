/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions

/-!
# Radial integrals outside a disc in the plane

The specialisation to the Euclidean plane of the polar-coordinate formulas outside a ball
`MeasureTheory.setIntegral_lt_norm_fun_norm_addHaar` and
`MeasureTheory.integrableOn_lt_norm_fun_norm_addHaar`. With the area `π` of the unit disc
(`EuclideanSpace.volume_ball_fin_two`), the prefactor becomes the circumference `2π` of the unit
circle (`EuclideanSpace.setIntegral_lt_norm_fun_norm_fin_two`), and the radial weight is `r`
(`EuclideanSpace.integrableOn_lt_norm_fun_norm_fin_two`).
-/

public section

open Set MeasureTheory Real

namespace EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Polar coordinates outside a disc in the plane.** The integral of a radial function `f ‖x‖`
over the points `x` of the Euclidean plane with `R < ‖x‖`, for `R ≥ 0`, is `2π` times the radial
integral `∫ r in Ioi R, r • f r`. -/
theorem setIntegral_lt_norm_fun_norm_fin_two (f : ℝ → F) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖}, f ‖x‖ = (2 * π) • ∫ r in Ioi R, r • f r := by
  rw [setIntegral_lt_norm_fun_norm_addHaar volume f hR]
  simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, pi_pos.le, mul_smul,
    ofNat_smul_eq_nsmul]

/-- **Integrability in polar coordinates outside a disc in the plane.** A radial function
`f ‖x‖` is integrable over the points `x` of the Euclidean plane with `R < ‖x‖`, for `R ≥ 0`, if
and only if `r • f r` is integrable over `Ioi R`. -/
theorem integrableOn_lt_norm_fun_norm_fin_two {f : ℝ → F} {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x ↦ f ‖x‖) {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖} ↔
      IntegrableOn (fun r ↦ r • f r) (Ioi R) := by
  rw [integrableOn_lt_norm_fun_norm_addHaar volume hR]
  simp

end EuclideanSpace
