/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Splitting a `1 / x` singularity between a cutoff and a square root

For `0 < a ≤ x`, TauCeti's `Real.rpow_le_rpow_sub_mul_rpow_of_exponent_le` with exponents `-1`
and `-1/2` gives `x⁻¹ ≤ a ^ (-1/2) x ^ (-1/2)`. For a quotient `w y / x` with `|w| ≤ 1` and
`|y| ≤ M` this splits the `1 / x` singularity between the cutoff `a` and a square root:
`|w y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`. When `a` is itself a variable of integration, both
factors are integrable near `0`, which is how this bound dominates the endpoint terms of a
plus-prescription integrand.

## Main statements

* `abs_mul_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half`:
  `|w y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))` for `0 < a ≤ x`, `|w| ≤ 1` and `|y| ≤ M`.
-/

public section

namespace EpsilonEridani

/-- For `0 < a ≤ x`, `|w| ≤ 1` and `|y| ≤ M`, `|w y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`: the
exponent raise `Real.rpow_le_rpow_sub_mul_rpow_of_exponent_le` from `-1` to `-1/2`, multiplied by
the bounded numerator, splits the `1 / x` singularity of the quotient between the cutoff `a` and a
square root. -/
theorem abs_mul_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half {a x w y M : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hw : |w| ≤ 1) (hy : |y| ≤ M) :
    |w * y / x| ≤ M * (a ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ)) := by
  have hx : 0 < x := ha.trans_le hax
  have hwy : |w * y| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul hw hy (abs_nonneg y) zero_le_one).trans_eq (one_mul M)
  have h := mul_le_mul hwy
    (Real.rpow_le_rpow_sub_mul_rpow_of_exponent_le ha hax (by norm_num : (-1 : ℝ) ≤ -(1 / 2)))
    (Real.rpow_nonneg hx.le _) ((abs_nonneg _).trans hwy)
  rw [Real.rpow_neg_one, show (-1 : ℝ) - -(1 / 2) = -(1 / 2) by norm_num] at h
  rwa [abs_div, abs_of_pos hx, div_eq_mul_inv]

end EpsilonEridani
