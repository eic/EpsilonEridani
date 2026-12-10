/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The derivative of `(y - x) • f y` at `x` for a merely continuous `f`

The product rule gives the derivative of `y ↦ (y - x) • f y` at `x` as `f x` when `f` is
differentiable there. Differentiability of `f` is not needed: the slope of this function at `x`
is `f y` itself, so continuity of `f` at `x` is exactly what makes the derivative exist and
equal `f x`.

* `ContinuousWithinAt.hasDerivWithinAt_sub_smul`: if `f` is continuous at `x` within `s`, then
  `y ↦ (y - x) • f y` has derivative `f x` at `x` within `s`.
* `ContinuousAt.hasDerivAt_sub_smul`: the two-sided version.
-/

@[expose] public section

open Set Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : 𝕜 → F} {s : Set 𝕜} {x : 𝕜}

/-- If `f` is continuous at `x` within `s`, then `y ↦ (y - x) • f y` has derivative `f x` at `x`
within `s`; no differentiability of `f` is needed. -/
theorem ContinuousWithinAt.hasDerivWithinAt_sub_smul (hf : ContinuousWithinAt f s x) :
    HasDerivWithinAt (fun y => (y - x) • f y) (f x) s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (hf.mono sdiff_subset).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module, sub_self, zero_smul, sub_zero,
    inv_smul_smul₀ (sub_ne_zero.2 (notMem_singleton_iff.1 hy.2))]

/-- If `f` is continuous at `x`, then `y ↦ (y - x) • f y` has derivative `f x` at `x`; no
differentiability of `f` is needed. -/
theorem ContinuousAt.hasDerivAt_sub_smul (hf : ContinuousAt f x) :
    HasDerivAt (fun y => (y - x) • f y) (f x) x := by
  rw [← hasDerivWithinAt_univ]
  exact hf.continuousWithinAt.hasDerivWithinAt_sub_smul
