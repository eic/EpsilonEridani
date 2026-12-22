/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Splitting a `1 / x` singularity between a cutoff and a square root

For `0 < a ≤ x`, TauCeti's `Real.rpow_le_rpow_sub_mul_rpow` at exponents `γ = -1` and
`β = -1/2`, fed the antitonicity of the power `-1/2` (`Real.rpow_le_rpow_of_nonpos`), gives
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
  have hexp : (-1 : ℝ) - -(1 / 2) = -(1 / 2) := by norm_num
  -- TauCeti's power trade at `γ = -1`, `β = -1/2`, from the antitonicity of `t ↦ t ^ (-1/2)`.
  have hinv : x⁻¹ ≤ a ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ) := by
    have h := Real.rpow_le_rpow_sub_mul_rpow (R₁ := a) (γ := -1) (β := -(1 / 2)) hx
      (by rw [hexp]; exact Real.rpow_le_rpow_of_nonpos ha hax (by norm_num))
    rwa [hexp, Real.rpow_neg_one] at h
  rw [abs_div, abs_of_pos hx, div_eq_mul_inv]
  exact mul_le_mul hy hinv (inv_nonneg.2 hx.le) ((abs_nonneg _).trans hy)

end EpsilonEridani
