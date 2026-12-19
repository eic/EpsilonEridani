/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Bounds on a bounded numerator times a real power

For `0 < a ≤ x` and `s ≤ t`, TauCeti's `Real.rpow_le_rpow_sub_mul_rpow_of_exponent_le` raises
the exponent of `x ^ s` to `t` at the cost of the constant `a ^ (s - t)`. Multiplied by a
numerator `z` with `|z| ≤ M`, this gives `|z| x ^ s ≤ M (a ^ (s - t) x ^ t)`. Its `s = -1`,
`t = -1/2` instance splits the `1 / x` singularity of a quotient `w y / x` with `|w| ≤ 1` and
`|y| ≤ M` between the cutoff `a` and a square root: `|w y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`. When
`a` is itself a variable of integration, both factors are integrable near `0`, which is how this
bound dominates the endpoint terms of a plus-prescription integrand.

## Main statements

* `abs_mul_rpow_le_mul_rpow_sub_mul_rpow_of_exponent_le`: `|z| x ^ s ≤ M (a ^ (s - t) x ^ t)`
  for `0 < a ≤ x`, `s ≤ t` and `|z| ≤ M`.
* `abs_mul_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half`:
  `|w y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))` for `0 < a ≤ x`, `|w| ≤ 1` and `|y| ≤ M`.
-/

public section

namespace EpsilonEridani

/-- For `0 < a ≤ x`, `s ≤ t` and `|z| ≤ M`, `|z| x ^ s ≤ M (a ^ (s - t) x ^ t)`: the exponent
raise `Real.rpow_le_rpow_sub_mul_rpow_of_exponent_le` multiplied by a bounded numerator. -/
theorem abs_mul_rpow_le_mul_rpow_sub_mul_rpow_of_exponent_le {a x s t z M : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hst : s ≤ t) (hz : |z| ≤ M) :
    |z| * x ^ s ≤ M * (a ^ (s - t) * x ^ t) :=
  calc |z| * x ^ s ≤ M * x ^ s :=
        mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (ha.le.trans hax) s)
    _ ≤ M * (a ^ (s - t) * x ^ t) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_sub_mul_rpow_of_exponent_le ha hax hst)
          ((abs_nonneg z).trans hz)

/-- For `0 < a ≤ x`, `|w| ≤ 1` and `|y| ≤ M`, `|w y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`: the
`s = -1`, `t = -1/2` case of `abs_mul_rpow_le_mul_rpow_sub_mul_rpow_of_exponent_le`, which
splits the `1 / x` singularity of the quotient between the cutoff `a` and a square root. -/
theorem abs_mul_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half {a x w y M : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hw : |w| ≤ 1) (hy : |y| ≤ M) :
    |w * y / x| ≤ M * (a ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ)) := by
  have hwy : |w * y| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul hw hy (abs_nonneg y) zero_le_one).trans_eq (one_mul M)
  have h := abs_mul_rpow_le_mul_rpow_sub_mul_rpow_of_exponent_le ha hax
    (by norm_num : (-1 : ℝ) ≤ -(1 / 2)) hwy
  rw [Real.rpow_neg_one, show (-1 : ℝ) - -(1 / 2) = -(1 / 2) by norm_num] at h
  rwa [abs_div, abs_of_pos (ha.trans_le hax), div_eq_mul_inv]

end EpsilonEridani
