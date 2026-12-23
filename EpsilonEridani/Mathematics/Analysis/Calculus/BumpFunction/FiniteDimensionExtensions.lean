/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth bump functions equal to one near a point

In a finite-dimensional real normed space, Mathlib's `exists_contDiff_tsupport_subset` provides a
smooth compactly supported function with values in `[0, 1]`, supported in a given neighbourhood `s`
of a point `x` and equal to `1` at `x`. This file records the variant equal to `1` on a whole
neighbourhood of `x`, as is needed to localise a wave function or a test function near `x` while
keeping it away from a singular set (for instance taking `s = {y}ᶜ` for a singular point `y ≠ x`).

## Main statements

* `exists_contDiff_tsupport_subset_eventuallyEq_one`: for `s ∈ 𝓝 x` there is a smooth compactly
  supported function with values in `[0, 1]`, topologically supported in `s` and equal to `1`
  near `x`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a set `s` is a neighbourhood of `x` in a finite-dimensional real normed space, there is a
smooth compactly supported function with values in `[0, 1]`, topologically supported in `s` and
equal to `1` on a neighbourhood of `x`: a bump function about `x` whose outer closed ball lies in
`s`. -/
theorem exists_contDiff_tsupport_subset_eventuallyEq_one {s : Set E} {x : E} {n : ℕ∞}
    (hs : s ∈ 𝓝 x) :
    ∃ f : E → ℝ, tsupport f ⊆ s ∧ HasCompactSupport f ∧ ContDiff ℝ n f ∧
      range f ⊆ Icc 0 1 ∧ f =ᶠ[𝓝 x] 1 := by
  obtain ⟨d, hd, hds⟩ := nhds_basis_closedBall.mem_iff.1 hs
  let φ : ContDiffBump x := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  refine ⟨φ, φ.tsupport_eq ▸ hds, φ.hasCompactSupport, φ.contDiff, ?_, φ.eventuallyEq_one⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨φ.nonneg, φ.le_one⟩
