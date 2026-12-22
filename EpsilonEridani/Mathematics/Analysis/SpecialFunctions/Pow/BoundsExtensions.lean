/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Splitting a `1 / x` singularity between a cutoff and a square root

For `0 < a ≤ x`, writing `x⁻¹ = x ^ (-1/2) x ^ (-1/2)` and applying the antitonicity of the
power `-1/2` (`Real.rpow_le_rpow_of_nonpos`) to one factor gives
`x⁻¹ ≤ a ^ (-1/2) x ^ (-1/2)`. Multiplied by a numerator with `|y| ≤ M`, this
splits the `1 / x` singularity of the quotient `y / x` between the cutoff `a` and a square root:
`|y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`. When `a` is itself a variable of integration, both
factors are integrable near `0`, which is how this bound dominates the endpoint terms of a
plus-prescription integrand.

## Main statements

* `abs_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half`:
  `|y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))` for `0 < a ≤ x` and `|y| ≤ M`.
-/

public section

namespace EpsilonEridani

/-- For `0 < a ≤ x` and `|y| ≤ M`, `|y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`: the `1 / x` singularity
of the quotient is split between the cutoff `a` and a square root. -/
theorem abs_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half {a x y M : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hy : |y| ≤ M) :
    |y / x| ≤ M * (a ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ)) := by
  have hx : 0 < x := ha.trans_le hax
  have hexp : (-(1 / 2) : ℝ) + -(1 / 2) = -1 := by norm_num
  have hinv : x⁻¹ = x ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hx, hexp, Real.rpow_neg_one]
  rw [abs_div, abs_of_pos hx, div_eq_mul_inv, hinv]
  exact mul_le_mul hy
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha hax (by norm_num))
      (Real.rpow_nonneg hx.le _))
    (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)) ((abs_nonneg _).trans hy)

end EpsilonEridani
