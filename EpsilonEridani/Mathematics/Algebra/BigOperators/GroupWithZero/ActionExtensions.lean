/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.BigOperators

/-!
# Weighted sums over the fibres of a map

Continues `Mathlib.Algebra.BigOperators.GroupWithZero.Action`. If the sum of `x` over each fibre of
a map `g` is multiplied by a weight that depends only on the value of `g`, the total is the sum of
`x i` with weight `f (g i)` (`Finset.sum_smul_sum_fiberwise_of_maps_to`). This is the weighted form
of `Finset.sum_fiberwise_of_maps_to`. In `Finset.sum_sum_fiberwise_smul_of_maps_to` the sums over
the fibres are the scalars and the function of the value of `g` takes values in a module.
-/

public section

namespace Finset

variable {ι κ R M : Type*} [DecidableEq κ] [AddCommMonoid M] {s : Finset ι} {t : Finset κ}
  {g : ι → κ}

/-- Summing `x` over the fibres of `g`, with a weight `f` on the values of `g`, is summing `x i`
with the weight `f (g i)`. -/
theorem sum_smul_sum_fiberwise_of_maps_to [DistribSMul R M] (h : ∀ i ∈ s, g i ∈ t) (f : κ → R)
    (x : ι → M) :
    ∑ j ∈ t, f j • ∑ i ∈ s with g i = j, x i = ∑ i ∈ s, f (g i) • x i := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Summing scalars `x` over the fibres of `g`, against a module-valued function `f` on the values
of `g`, is summing `x i` against `f (g i)`. -/
theorem sum_sum_fiberwise_smul_of_maps_to [Semiring R] [Module R M] (h : ∀ i ∈ s, g i ∈ t)
    (x : ι → R) (f : κ → M) :
    ∑ j ∈ t, (∑ i ∈ s with g i = j, x i) • f j = ∑ i ∈ s, x i • f (g i) := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_smul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Finset
