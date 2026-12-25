/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Countable convex combinations in a closed convex set

A closed convex set contains every finite convex combination of its points
(`Convex.centerMass_mem`), and, by passing to the limit, every countable one: if the weights
`w i ≥ 0` sum to one and the series `∑ w i • z i` of points `z i` of the set converges, its sum lies
in the set. The finite partial sums, renormalised by their total weight, are centres of mass of
points of the set and converge to the sum.

This is the form in which a Poisson average `exp (-t) * ∑ tⁿ / n! • Pⁿ x` stays in a convex set
invariant under a bounded operator `P`, which is the bounded case of the invariance criterion for
strongly continuous semigroups.

## Main results

* `Convex.mem_of_hasSum`: a convergent countable convex combination of points of a closed convex
  set lies in the set.
-/

public section

open Filter Topology

namespace Convex

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousSMul ℝ E] {s : Set E}

/-- A closed convex set contains the sum of every convergent countable convex combination of its
points: if `w i ≥ 0`, `∑ w i = 1`, `z i ∈ s` and `∑ w i • z i = y`, then `y ∈ s`. -/
theorem mem_of_hasSum (hs : Convex ℝ s) (hsc : IsClosed s) {w : ι → ℝ} {z : ι → E} {y : E}
    (hw₀ : ∀ i, 0 ≤ w i) (hw : HasSum w 1) (hz : ∀ i, z i ∈ s)
    (hy : HasSum (fun i ↦ w i • z i) y) : y ∈ s := by
  have hlim : Tendsto (fun F : Finset ι ↦ F.centerMass w z) atTop (𝓝 y) := by
    simpa [Finset.centerMass] using (hw.inv₀ one_ne_zero).smul hy
  refine hsc.mem_of_tendsto hlim ?_
  filter_upwards [hw.eventually (lt_mem_nhds zero_lt_one)] with F hF
  exact hs.centerMass_mem (fun i _ ↦ hw₀ i) hF fun i _ ↦ hz i

end Convex
