/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial expansion in powers of `1 - z`

Expanding `z^n = (1 - (1 - z))^n` and removing the constant term gives a sum of
positive powers of `1 - z`.
-/

public section

namespace EpsilonEridani

/-- The binomial expansion of `z^n - 1` in positive powers of `1 - z`. -/
theorem pow_sub_one_eq_sum_one_sub_pow_succ {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    z ^ n - 1 = ∑ j ∈ Finset.range n,
      (-1 : R) ^ (j + 1) * n.choose (j + 1) * (1 - z) ^ (j + 1) := by
  have hz : z = -(1 - z) + 1 := by ring
  nth_rw 1 [hz]
  rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_pow]
  ring

end EpsilonEridani
