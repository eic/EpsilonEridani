/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Points at a given distance from both ends of a segment

Mathlib describes the points equidistant from two points `x` and `y` of a Euclidean affine space as
the perpendicular bisector of the segment between them (`AffineSubspace.perpBisector`). This file
shows that in dimension at least two, possibly infinite, the common distance takes every value from
half the length of the segment upwards: two spheres of equal radius `r` around `x` and `y` intersect
as soon as `dist x y / 2 ≤ r`.

## Main statements

* `EpsilonEridani.EuclideanGeometry.exists_dist_eq_and_dist_eq`: in dimension at least two, there is
  a point at distance `r` from both `x` and `y` if `dist x y / 2 ≤ r`.
-/

public section

open AffineSubspace

namespace EpsilonEridani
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
  obtain ⟨e, he, hxe⟩ := TauCeti.exists_norm_eq_one_inner_eq_zero_of_one_lt_rank
    (Cardinal.two_le_iff_one_lt.1 hV) (y -ᵥ x)
  -- Move from the midpoint in the direction `e`, orthogonal to the segment.
  set z := √(r ^ 2 - (dist x y / 2) ^ 2) • e +ᵥ midpoint ℝ x y with hz
  have hzm : dist z (midpoint ℝ x y) = √(r ^ 2 - (dist x y / 2) ^ 2) := by
    rw [hz, dist_vadd_left, norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hzxy : dist z x = dist z y := by
    rw [← mem_perpBisector_iff_dist_eq, mem_perpBisector_iff_inner_eq_zero, hz, vadd_vsub,
      real_inner_smul_left, real_inner_comm, hxe, mul_zero]
  have hzy : dist z y = r := by
    have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      z x y
    rw [hzxy, hzm, Real.sq_sqrt hs] at h
    exact (sq_eq_sq₀ dist_nonneg hr₀).1 (by linarith)
  exact ⟨z, (dist_comm _ _).trans (hzxy.trans hzy), hzy⟩

end EuclideanGeometry
end EpsilonEridani
