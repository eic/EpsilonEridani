/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Nat.Basic

/-!
# Natural-number products

The product of a natural number and its predecessor is positive exactly from two onward.
-/

public section

/-- The product of `n` and its predecessor is positive exactly when `n` is at least two. -/
theorem Nat.mul_sub_one_pos_iff (n : ℕ) : 0 < n * (n - 1) ↔ 2 ≤ n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero, not_or]
  omega
