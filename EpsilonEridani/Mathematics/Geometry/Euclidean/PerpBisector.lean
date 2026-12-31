/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.Rotation

/-!
# Points at a given distance from both ends of a segment

Mathlib describes the points equidistant from two points `x` and `y` of a Euclidean affine space as
the perpendicular bisector of the segment between them (`AffineSubspace.perpBisector`). This file
shows that in dimension at least two the common distance takes every value from half the length of
the segment upwards: two spheres of equal radius `r` around `x` and `y` intersect as soon as
`dist x y / 2 ≤ r`.

## Main statements

* `EuclideanGeometry.exists_dist_eq_and_dist_eq`: there is a point at distance `r` from both `x`
  and `y` if `dist x y / 2 ≤ r`.
-/

public section

open Module

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a Euclidean affine space of dimension at least two, every length `r` that is at least half
the distance between `x` and `y` is the common distance of some point `z` from `x` and from `y`. -/
theorem exists_dist_eq_and_dist_eq (hV : 2 ≤ finrank ℝ V) {x y : P} {r : ℝ}
    (hr : dist x y / 2 ≤ r) : ∃ z, dist x z = r ∧ dist z y = r := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by lia)
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ dist x y / 2).trans hr
  -- A vector `v` of length `r` with the same inner product with `y -ᵥ x` as the midpoint.
  obtain ⟨v, hv, hvd⟩ : ∃ v : V, ‖v‖ = r ∧ inner ℝ v (y -ᵥ x) = ‖y -ᵥ x‖ ^ 2 / 2 := by
    rcases eq_or_ne x y with rfl | hxy
    · obtain ⟨v, hv⟩ := exists_norm_eq V hr₀
      exact ⟨v, hv, by simp⟩
    have hd : 0 < ‖y -ᵥ x‖ := norm_pos_iff.2 (vsub_ne_zero.2 hxy.symm)
    have hw : ‖(r / ‖y -ᵥ x‖) • (y -ᵥ x)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ r hd.ne']
    obtain ⟨v, hv, h⟩ := InnerProductSpace.exists_norm_eq_inner_eq hV
      ((r / ‖y -ᵥ x‖) • (y -ᵥ x)) (s := r * ‖y -ᵥ x‖ / 2) (by
        rw [dist_comm, dist_eq_norm_vsub V] at hr
        rw [hw, abs_of_nonneg (by positivity)]
        nlinarith)
    refine ⟨v, hv.trans hw, ?_⟩
    rcases hr₀.eq_or_lt with rfl | hr'
    · rw [dist_comm, dist_eq_norm_vsub V] at hr
      linarith
    rw [inner_smul_right] at h
    field_simp at h ⊢
    linarith
  refine ⟨v +ᵥ x, by simpa using hv, ?_⟩
  rw [dist_comm, dist_eq_norm_vsub V, vsub_vadd_eq_vsub_sub, ← sq_eq_sq₀ (norm_nonneg _) hr₀,
    norm_sub_sq_real, real_inner_comm, hvd, hv]
  ring

end EuclideanGeometry
