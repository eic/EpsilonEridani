/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Algebra.Field

/-!
# Continuity of a shifted integral power

## Main statement

* `EpsilonEridani.continuousOn_sub_zpow₀`: `w ↦ (w - a) ^ k` is continuous on a set that does not
  contain `a`, and on every set if `0 ≤ k`. The kernels of Cauchy's integral formula and of the
  Laurent coefficients are of this form.
-/

public section

namespace EpsilonEridani

/-- In a topological division ring, `w ↦ (w - a) ^ k` is continuous on a set `s`, for an integer
`k`, provided that `s` does not contain `a` or `k` is nonnegative. -/
theorem continuousOn_sub_zpow₀ {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] {a : K} {s : Set K} {k : ℤ} (h : a ∉ s ∨ 0 ≤ k) :
    ContinuousOn (fun w ↦ (w - a) ^ k) s :=
  (continuousOn_id.sub continuousOn_const).zpow₀ k fun _ hw ↦
    h.imp_left fun ha ↦ sub_ne_zero.2 (ne_of_mem_of_not_mem hw ha)

end EpsilonEridani
