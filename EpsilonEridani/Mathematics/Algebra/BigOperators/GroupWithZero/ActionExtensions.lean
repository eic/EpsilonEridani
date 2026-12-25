/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Weighted sums over the fibres of a map

Continues `Mathlib.Algebra.BigOperators.GroupWithZero.Action`. If the sum of `x` over each fibre of
a map `g` is multiplied by a weight that depends only on the value of `g`, the total is the sum of
`x i` with weight `f (g i)` (`Finset.sum_smul_sum_fiberwise_of_maps_to`). This is the weighted form
of `Finset.sum_fiberwise_of_maps_to`.
-/

public section

namespace Finset

variable {ι κ R M : Type*} [DecidableEq κ] [AddCommMonoid M] [DistribSMul R M] {s : Finset ι}
  {t : Finset κ} {g : ι → κ}

/-- Summing `x` over the fibres of `g`, with a weight `f` on the values of `g`, is summing `x i`
with the weight `f (g i)`. -/
theorem sum_smul_sum_fiberwise_of_maps_to (h : ∀ i ∈ s, g i ∈ t) (f : κ → R) (x : ι → M) :
    ∑ j ∈ t, f j • ∑ i ∈ s with g i = j, x i = ∑ i ∈ s, f (g i) • x i := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Finset
