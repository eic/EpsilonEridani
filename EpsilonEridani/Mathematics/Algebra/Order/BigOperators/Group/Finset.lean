/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Tactic.Abel

/-!
# Sums of absolute values split by sign

In a linearly ordered additive commutative group, an element is its absolute value less twice
its absolute value if it is negative, and itself otherwise (`abs_sub_two_nsmul_ite_neg_eq_self`):
a negative `a = |a| - 2 • |a|` cancels twice its own magnitude. Over a `Finset s`, the absolute
values `|f i|` of the negative terms `f i < 0` sum to at most the total `∑ |f i|`
(`Finset.sum_abs_filter_neg_le_sum_abs`), and the sum of the terms is the total absolute value
less twice that of the negative terms (`Finset.sum_eq_sum_abs_sub_two_nsmul_sum_abs_filter_neg`).
-/

public section

variable {ι M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

/-- An element is its absolute value less twice its absolute value if it is negative: on a
negative `a`, `a = |a| - 2 • |a|`; on a non-negative one, `a = |a|`. -/
theorem abs_sub_two_nsmul_ite_neg_eq_self (a : M) :
    |a| - 2 • (if a < 0 then |a| else 0) = a := by
  split_ifs with h
  · rw [abs_of_neg h, two_nsmul]; abel
  · rw [abs_of_nonneg (not_lt.1 h), nsmul_zero, sub_zero]

namespace Finset

variable (s : Finset ι) (f : ι → M)

/-- The absolute values of the negative terms sum to at most the total absolute value. -/
theorem sum_abs_filter_neg_le_sum_abs : ∑ i ∈ s with f i < 0, |f i| ≤ ∑ i ∈ s, |f i| :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- The sum of the terms is the total absolute value less twice the absolute value of the
negative terms. -/
theorem sum_eq_sum_abs_sub_two_nsmul_sum_abs_filter_neg :
    ∑ i ∈ s, f i = ∑ i ∈ s, |f i| - 2 • ∑ i ∈ s with f i < 0, |f i| := by
  rw [sum_filter, ← sum_nsmul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (abs_sub_two_nsmul_ite_neg_eq_self (f i)).symm

end Finset
