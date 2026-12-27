/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz functions along a bounded scalar action

For a bounded scalar action the points `a • x` and `b • x` are at distance at most
`dist a b * dist x 0` (`dist_pair_smul`). A Lipschitz function of the point is therefore Lipschitz
in the scalar, with a constant proportional to the distance of `x` from the origin. With `b = 1`
this controls the change of the function when its argument is rescaled, which is what makes an
integral over the scale `a` converge against a kernel singular at `a = 1`.

## Main results

* `LipschitzWith.dist_pair_smul_le`: `dist (f (a • x)) (f (b • x)) ≤ K * (dist a b * dist x 0)` for
  a `K`-Lipschitz function `f`.
* `LipschitzWith.dist_smul_le_of_le_one`: `dist (f (a • x)) (f x) ≤ K * dist x 0 * (1 - a)` for a
  `K`-Lipschitz function `f` and a real scale `a ≤ 1`.
-/

public section

open scoped NNReal

/-- A `K`-Lipschitz function `f` changes by at most `K * (dist a b * dist x 0)` between the
multiples `a • x` and `b • x` of a point. -/
theorem LipschitzWith.dist_pair_smul_le {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] [Zero α] [Zero β] [SMul α β] [IsBoundedSMul α β] {K : ℝ≥0} {f : β → γ}
    (hf : LipschitzWith K f) (a b : α) (x : β) :
    dist (f (a • x)) (f (b • x)) ≤ K * (dist a b * dist x 0) :=
  hf.dist_le_mul_of_le (dist_pair_smul a b x)

/-- A `K`-Lipschitz function `f` changes by at most `K * dist x 0 * (1 - a)` when its argument `x`
is rescaled by a real number `a ≤ 1`. -/
theorem LipschitzWith.dist_smul_le_of_le_one {β γ : Type*} [PseudoMetricSpace β]
    [PseudoMetricSpace γ] [Zero β] [MulAction ℝ β] [IsBoundedSMul ℝ β] {K : ℝ≥0} {f : β → γ}
    (hf : LipschitzWith K f) {a : ℝ} (ha : a ≤ 1) (x : β) :
    dist (f (a • x)) (f x) ≤ K * dist x 0 * (1 - a) := by
  have h := hf.dist_pair_smul_le a 1 x
  rw [one_smul, dist_comm a, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ha)] at h
  exact h.trans_eq (by ring)
