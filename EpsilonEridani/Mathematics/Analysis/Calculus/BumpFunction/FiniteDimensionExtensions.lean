/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth bump functions separating two points

In a finite-dimensional real normed space, Mathlib's `exists_contDiff_tsupport_subset` provides a
smooth compactly supported function supported in a given neighbourhood of a point `x` and equal to
`1` at `x`. This file records the variant equal to `1` on a whole neighbourhood of `x` and vanishing
near a second point `y ≠ x`, as is needed to localise a wave function or a test function near `x`
while keeping it away from a singular point `y`.

## Main statements

* `exists_contDiff_hasCompactSupport_eventuallyEq_one`: for `x ≠ y` there is a smooth compactly
  supported function equal to `1` near `x` whose topological support avoids `y`.
-/

public section

open Filter Metric Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For two distinct points `x ≠ y` of a finite-dimensional real normed space, there is a smooth
compactly supported function equal to `1` near `x` whose topological support does not contain `y`:
a bump function about `x` of outer radius `dist x y / 2`. -/
theorem exists_contDiff_hasCompactSupport_eventuallyEq_one {x y : E} (hxy : x ≠ y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ y ∉ tsupport g ∧ g =ᶠ[𝓝 x] 1 := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let φ : ContDiffBump x := ⟨dist x y / 4, dist x y / 2, by positivity, by linarith⟩
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, fun hy ↦ ?_, φ.eventuallyEq_one⟩
  rw [φ.tsupport_eq, mem_closedBall, dist_comm] at hy
  simp only [φ] at hy
  linarith
