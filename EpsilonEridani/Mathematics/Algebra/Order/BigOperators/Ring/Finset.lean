/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Sums of absolute values split by sign

Over a `Finset s` in a linearly ordered commutative ring, the absolute values `|f i|` of the
negative terms `f i < 0` sum to at most the total `∑ |f i|`
(`Finset.sum_abs_filter_neg_le_sum_abs`), and the sum of the terms is the total absolute value
less twice that of the negative terms (`Finset.sum_eq_sum_abs_sub_two_mul_sum_abs_filter_neg`):
each negative term `f i = |f i| - 2 |f i|` cancels twice its own magnitude.
-/

public section

namespace Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] (s : Finset ι) (f : ι → R)

/-- The absolute values of the negative terms sum to at most the total absolute value. -/
theorem sum_abs_filter_neg_le_sum_abs : ∑ i ∈ s with f i < 0, |f i| ≤ ∑ i ∈ s, |f i| :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- The sum of the terms is the total absolute value less twice the absolute value of the
negative terms. -/
theorem sum_eq_sum_abs_sub_two_mul_sum_abs_filter_neg :
    ∑ i ∈ s, f i = ∑ i ∈ s, |f i| - 2 * ∑ i ∈ s with f i < 0, |f i| := by
  -- On a negative term `f = |f| - 2 |f|`; on a non-negative one `f = |f|`.
  have h : ∀ i ∈ s, f i = |f i| - 2 * if f i < 0 then |f i| else 0 := by
    intro i _
    split_ifs with hi
    · rw [abs_of_neg hi]; ring
    · rw [abs_of_nonneg (not_lt.1 hi)]; ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_filter]

end Finset
