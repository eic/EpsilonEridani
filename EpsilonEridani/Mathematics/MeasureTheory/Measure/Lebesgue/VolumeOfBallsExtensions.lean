/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions

/-!
# Radial integrals in the plane, and the area of the unit sphere in space

The specialisation to the Euclidean plane of the polar-coordinate formulas over a set of radii
`MeasureTheory.setIntegral_preimage_norm_fun_norm_addHaar` and
`MeasureTheory.integrableOn_preimage_norm_fun_norm_addHaar`. With the area `π` of the unit disc
(`EuclideanSpace.volume_ball_fin_two`), the prefactor becomes the circumference `2π` of the unit
circle (`EuclideanSpace.setIntegral_preimage_norm_fun_norm_fin_two`), and the radial weight is `r`
(`EuclideanSpace.integrableOn_preimage_norm_fun_norm_fin_two`). The case outside a disc is
`EuclideanSpace.setIntegral_lt_norm_fun_norm_fin_two` and
`EuclideanSpace.integrableOn_lt_norm_fun_norm_fin_two`, and the integral over a disc centred at
the origin is `EuclideanSpace.setIntegral_ball_fun_norm_fin_two`.

In three dimensions, the volume `4π / 3` of the unit ball (`EuclideanSpace.volume_ball_fin_three`)
gives the total mass `4π` of the sphere measure `volume.toSphere` on the unit sphere
(`EuclideanSpace.volume_toSphere_real_univ_fin_three`).
-/

public section

open Set MeasureTheory Real

namespace EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Polar coordinates in the plane over a set of radii.** The integral of a radial function
`f ‖x‖` over the points `x` of the Euclidean plane with `‖x‖ ∈ s`, for a measurable `s`, is `2π`
times the radial integral `∫ r in Ioi 0 ∩ s, r • f r`. -/
theorem setIntegral_preimage_norm_fun_norm_fin_two (f : ℝ → F) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in ((‖·‖) ⁻¹' s : Set (EuclideanSpace ℝ (Fin 2))), f ‖x‖ =
      (2 * π) • ∫ r in Ioi 0 ∩ s, r • f r := by
  rw [setIntegral_preimage_norm_fun_norm_addHaar volume f hs]
  simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, pi_pos.le, mul_smul,
    ofNat_smul_eq_nsmul]

/-- **Integrability in polar coordinates in the plane over a set of radii.** A radial function
`f ‖x‖` is integrable over the points `x` of the Euclidean plane with `‖x‖ ∈ s`, for a measurable
`s`, if and only if `r • f r` is integrable over `Ioi 0 ∩ s`. -/
theorem integrableOn_preimage_norm_fun_norm_fin_two {f : ℝ → F} {s : Set ℝ}
    (hs : MeasurableSet s) :
    IntegrableOn (fun x ↦ f ‖x‖) ((‖·‖) ⁻¹' s : Set (EuclideanSpace ℝ (Fin 2))) ↔
      IntegrableOn (fun r ↦ r • f r) (Ioi 0 ∩ s) := by
  rw [integrableOn_preimage_norm_fun_norm_addHaar volume hs]
  simp

/-- **Polar coordinates outside a disc in the plane.** The integral of a radial function `f ‖x‖`
over the points `x` of the Euclidean plane with `R < ‖x‖`, for `R ≥ 0`, is `2π` times the radial
integral `∫ r in Ioi R, r • f r`. -/
theorem setIntegral_lt_norm_fun_norm_fin_two (f : ℝ → F) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖}, f ‖x‖ = (2 * π) • ∫ r in Ioi R, r • f r := by
  have h := setIntegral_preimage_norm_fun_norm_fin_two f (measurableSet_Ioi (a := R))
  rwa [Ioi_inter_Ioi, max_eq_right hR] at h

/-- **Polar coordinates on a disc in the plane.** The integral of a radial function `f ‖x‖` over
the disc `‖x‖ < R` of the Euclidean plane is `2π` times the radial integral
`∫ r in Ioo 0 R, r • f r`. -/
theorem setIntegral_ball_fun_norm_fin_two (f : ℝ → F) (R : ℝ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ‖x‖ =
      (2 * π) • ∫ r in Ioo 0 R, r • f r := by
  rw [_root_.ball_zero_eq, ← Ioi_inter_Iio]
  exact setIntegral_preimage_norm_fun_norm_fin_two f measurableSet_Iio

/-- **Integrability in polar coordinates outside a disc in the plane.** A radial function
`f ‖x‖` is integrable over the points `x` of the Euclidean plane with `R < ‖x‖`, for `R ≥ 0`, if
and only if `r • f r` is integrable over `Ioi R`. -/
theorem integrableOn_lt_norm_fun_norm_fin_two {f : ℝ → F} {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x ↦ f ‖x‖) {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖} ↔
      IntegrableOn (fun r ↦ r • f r) (Ioi R) := by
  have h := integrableOn_preimage_norm_fun_norm_fin_two (f := f) (measurableSet_Ioi (a := R))
  rwa [Ioi_inter_Ioi, max_eq_right hR] at h

/-- The sphere measure `volume.toSphere` of the unit sphere in `ℝ³` has total mass `4π`. -/
theorem volume_toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * π := by
  rw [measureReal_def, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

end EuclideanSpace
