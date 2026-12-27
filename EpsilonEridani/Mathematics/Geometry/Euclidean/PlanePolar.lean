/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Sphere.Circle

/-!
# Polar form of a vector of the Euclidean plane

A vector of `EuclideanSpace ℝ (Fin 2)` is its norm times a unit vector `(cos φ, sin φ)`. Mathlib
states this for complex numbers (`Complex.norm_mul_cos_arg`, `Complex.norm_mul_sin_arg`) and gives
the polar chart of `ℝ × ℝ` (`polarCoord`). The Euclidean plane is the form in which a transverse
momentum and its azimuth appear in scattering kinematics.

## Main statements

* `EuclideanSpace.norm_cos_sin`: the vector `(cos φ, sin φ)` has norm one.
* `EuclideanSpace.exists_norm_smul_cos_sin_eq`: every vector of the plane is its norm times
  `(cos φ, sin φ)` for some `φ ∈ (-π, π]`.
-/

public section

namespace EuclideanSpace

open Real Set

/-- The vector `(cos φ, sin φ)` of the Euclidean plane is a unit vector. -/
@[simp]
theorem norm_cos_sin (φ : ℝ) : ‖(!₂[cos φ, sin φ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp, norm_eq_of_mem_sphere]

/-- Every vector of the Euclidean plane is its norm times `(cos φ, sin φ)` for some azimuth
`φ ∈ (-π, π]`. -/
theorem exists_norm_smul_cos_sin_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ ∈ Ioc (-π) π, ‖v‖ • !₂[cos φ, sin φ] = v := by
  let w : ℂ := ⟨v 0, v 1⟩
  have hw : ‖v‖ = ‖w‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
    simp [w, Fin.sum_univ_two]
  refine ⟨w.arg, Complex.arg_mem_Ioc w, ?_⟩
  ext i
  fin_cases i <;> simp [hw, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, w]

end EuclideanSpace
