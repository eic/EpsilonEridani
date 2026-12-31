/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A geometric series in the square of a ratio

For `‖w‖ < ‖z‖` in a normed field, expanding `1 / (z (z² - w²))` in powers of `w / z` gives the
geometric series `∑ₖ w^(2k) / z^(2k+3)`. With `z = x` on a cut this is the kernel of a dispersion
relation for an even function with one subtraction.

## Main statements

* `sq_sub_sq_ne_zero_of_norm_lt`: `z² - w²` does not vanish for `‖w‖ < ‖z‖`.
* `hasSum_div_pow_mul_pow`: the expansion of `b / (z (z² - w²))`.
-/

public section

namespace EpsilonEridani

/-- The squares of two elements of different norm are different: `z² - w² ≠ 0` for `‖w‖ < ‖z‖`. -/
theorem sq_sub_sq_ne_zero_of_norm_lt {𝕜 : Type*} [NormedDivisionRing 𝕜] {w z : 𝕜}
    (h : ‖w‖ < ‖z‖) : z ^ 2 - w ^ 2 ≠ 0 := fun h₀ ↦ by
  have hnorm := congrArg norm (sub_eq_zero.mp h₀)
  rw [norm_pow, norm_pow] at hnorm
  exact (pow_lt_pow_left₀ h (norm_nonneg w) two_ne_zero).ne' hnorm

/-- For `‖w‖ < ‖z‖`, `b / (z (z² - w²))` is the sum of the geometric series
`∑ₖ b w^(2k) / z^(2k+3)`. -/
theorem hasSum_div_pow_mul_pow {𝕜 : Type*} [NormedField 𝕜] {w z : 𝕜} (h : ‖w‖ < ‖z‖) (b : 𝕜) :
    HasSum (fun k : ℕ ↦ b / z ^ (2 * k + 3) * w ^ (2 * k)) (b / (z * (z ^ 2 - w ^ 2))) := by
  have hz0 : 0 < ‖z‖ := (norm_nonneg w).trans_lt h
  have hz : z ≠ 0 := norm_pos_iff.mp hz0
  have hne := sq_sub_sq_ne_zero_of_norm_lt h
  have hratio : ‖(w / z) ^ 2‖ < 1 := by
    rw [norm_pow, norm_div]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hz0).mpr h) two_ne_zero
  have hval : b / z ^ 3 * (1 - (w / z) ^ 2)⁻¹ = b / (z * (z ^ 2 - w ^ 2)) := by
    have hsub : 1 - (w / z) ^ 2 = (z ^ 2 - w ^ 2) / z ^ 2 := by field_simp
    rw [hsub]
    field_simp
  rw [← hval]
  refine ((hasSum_geometric_of_norm_lt_one hratio).mul_left (b / z ^ 3)).congr_fun fun k ↦ ?_
  rw [← pow_mul, div_pow]
  field_simp
  ring

end EpsilonEridani
