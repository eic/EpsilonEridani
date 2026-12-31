/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Points at a given distance from both ends of a segment

Mathlib describes the points equidistant from two points `x` and `y` of a Euclidean affine space as
the perpendicular bisector of the segment between them (`AffineSubspace.perpBisector`). This file
shows that in dimension at least two, possibly infinite, the common distance takes every value from
half the length of the segment upwards: two spheres of equal radius `r` around `x` and `y` intersect
as soon as `dist x y / 2 ≤ r`.

## Main statements

* `EuclideanGeometry.exists_dist_eq_and_dist_eq`: in dimension at least two, there is a point at
  distance `r` from both `x` and `y` if `dist x y / 2 ≤ r`.
-/

public section

open AffineSubspace

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a Euclidean affine space of dimension at least two, possibly infinite, every length `r` that
is at least half the distance between `x` and `y` is the common distance of some point `z` from `x`
and from `y`. -/
theorem exists_dist_eq_and_dist_eq (hV : 2 ≤ Module.rank ℝ V) {x y : P} {r : ℝ}
    (hr : dist x y / 2 ≤ r) : ∃ z, dist x z = r ∧ dist z y = r := by
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ dist x y / 2).trans hr
  have hs : 0 ≤ r ^ 2 - (dist x y / 2) ^ 2 := sub_nonneg.2 (by gcongr)
  -- In dimension at least two the bisector contains vectors `w` of every length.
  have : Nontrivial (perpBisector x y).direction := by
    rw [direction_perpBisector, Submodule.nontrivial_iff_ne_bot, ne_eq,
      Submodule.orthogonal_eq_bot_iff]
    intro h
    have h₁ := rank_span_le (R := ℝ) ({y -ᵥ x} : Set V)
    rw [h, rank_top, Cardinal.mk_singleton] at h₁
    exact absurd (hV.trans h₁) (by simp)
  obtain ⟨w, hw⟩ := exists_norm_eq (perpBisector x y).direction (Real.sqrt_nonneg _)
  have hz := vadd_mem_of_mem_direction w.property (midpoint_mem_perpBisector x y)
  have hzx : dist ((w : V) +ᵥ midpoint ℝ x y) x = r := by
    have horth : inner ℝ (w : V) (midpoint ℝ x y -ᵥ x) = 0 := by
      have h := mem_perpBisector_iff_inner_eq_zero.1 hz
      rw [vadd_vsub] at h
      rw [midpoint_vsub_left, inner_smul_right, h, mul_zero]
    rw [← sq_eq_sq₀ dist_nonneg hr₀, dist_eq_norm_vsub V, vadd_vsub_assoc, norm_add_sq_real, horth,
      ← dist_eq_norm_vsub V, dist_midpoint_left (𝕜 := ℝ), Submodule.norm_coe, hw, Real.sq_sqrt hs]
    norm_num
    ring
  exact ⟨_, (dist_comm _ _).trans hzx, (mem_perpBisector_iff_dist_eq.1 hz).symm.trans hzx⟩

end EuclideanGeometry
