/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators

/-!
# Sums of scalars over the fibres of a map

Continues `Mathlib.Algebra.Module.BigOperators`. If the sum of the scalars `x` over each fibre of a
map `g` multiplies an element of a module that depends only on the value of `g`, the total is the
sum of the elements `f (g i)` with coefficients `x i` (`Finset.sum_sum_fiberwise_smul_of_maps_to`).
-/

public section

namespace Finset

variable {ι κ R M : Type*} [DecidableEq κ] [Semiring R] [AddCommMonoid M] [Module R M]
  {s : Finset ι} {t : Finset κ} {g : ι → κ}

/-- Summing scalars `x` over the fibres of `g`, against a module-valued function `f` on the values
of `g`, is summing `x i` against `f (g i)`. -/
theorem sum_sum_fiberwise_smul_of_maps_to (h : ∀ i ∈ s, g i ∈ t) (x : ι → R) (f : κ → M) :
    ∑ j ∈ t, (∑ i ∈ s with g i = j, x i) • f j = ∑ i ∈ s, x i • f (g i) := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_smul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Finset
