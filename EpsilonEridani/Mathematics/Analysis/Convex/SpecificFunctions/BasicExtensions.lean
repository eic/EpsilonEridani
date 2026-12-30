/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Bernoulli's inequality for negative real exponents

Mathlib's `one_add_mul_self_lt_rpow_one_add` and `one_add_mul_self_le_rpow_one_add` state
Bernoulli's inequality `1 + p s ≤ (1 + s) ^ p` for real exponents `p ≥ 1`. The inequality also holds
for `p ≤ 0`, on the open half-line `-1 < s` where `(1 + s) ^ p` is a power of a positive number.

## Main results

* `one_add_mul_self_le_rpow_one_add_of_nonpos`: `1 + p s ≤ (1 + s) ^ p` for `p ≤ 0`.
* `one_add_mul_self_lt_rpow_one_add_of_neg`: the inequality is strict for `p < 0` and `s ≠ 0`.
-/

public section

/-- **Bernoulli's inequality for non-positive real exponents**: `1 + p s ≤ (1 + s) ^ p` for `p ≤ 0`
and `-1 < s`. -/
theorem one_add_mul_self_le_rpow_one_add_of_nonpos {s : ℝ} (hs : -1 < s) {p : ℝ} (hp : p ≤ 0) :
    1 + p * s ≤ (1 + s) ^ p := by
  have hs' : 0 < 1 + s := by linarith
  rw [Real.rpow_def_of_pos hs']
  nlinarith [Real.add_one_le_exp (Real.log (1 + s) * p), Real.log_le_sub_one_of_pos hs']

/-- **Bernoulli's inequality for negative real exponents**, strict form: `1 + p s < (1 + s) ^ p` for
`p < 0`, `-1 < s` and `s ≠ 0`. -/
theorem one_add_mul_self_lt_rpow_one_add_of_neg {s : ℝ} (hs : -1 < s) (hs' : s ≠ 0) {p : ℝ}
    (hp : p < 0) : 1 + p * s < (1 + s) ^ p := by
  have hs1 : 0 < 1 + s := by linarith
  rw [Real.rpow_def_of_pos hs1]
  nlinarith [Real.add_one_le_exp (Real.log (1 + s) * p),
    Real.log_lt_sub_one_of_pos hs1 (by simpa using hs')]
