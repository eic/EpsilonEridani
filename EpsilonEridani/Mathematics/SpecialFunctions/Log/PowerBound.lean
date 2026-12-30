/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Powers times logarithms are bounded by a slightly larger power

For `p > 0` the function `u ^ p (1 + |log u|) ^ m` vanishes at `u = 0`, and at infinity it grows
more slowly than `u ^ (p + 2 ε)` for every `ε > 0`. It is therefore bounded on the whole half-line
`u ≥ 0` by a multiple of `(1 + u ^ 2) ^ (p / 2 + ε)`. This turns the convergence of a logarithmic
moment of a weight into the convergence of a pure power moment.

## Main results

* `EpsilonEridani.exists_rpow_mul_one_add_abs_log_pow_le`: the bound.
-/

public section

open Real

namespace EpsilonEridani

/-- For `p > 0` and `ε > 0`, the function `u ^ p (1 + |log u|) ^ m` is bounded on `u ≥ 0` by a
multiple of `(1 + u ^ 2) ^ (p / 2 + ε)`. -/
theorem exists_rpow_mul_one_add_abs_log_pow_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ p * (1 + |log u|) ^ m ≤ B * (1 + u ^ 2) ^ (p / 2 + ε) := by
  set δ : ℝ := min p (2 * ε) / (m + 1) with hδ
  have hmin : 0 < min p (2 * ε) := lt_min hp (by positivity)
  have hδ0 : 0 < δ := by positivity
  have hδm : δ * m ≤ min p (2 * ε) := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hmin.le
  -- For `v ≥ 1`, `1 + log v ≤ (1 + 1 / δ) v ^ δ`; it is used with `v = u` and with `v = 1 / u`.
  have hlog {v : ℝ} (hv : 1 ≤ v) : (1 + log v) ^ m ≤ (1 + 1 / δ) ^ m * v ^ (δ * m) := by
    have hv0 : 0 ≤ v := zero_le_one.trans hv
    rw [rpow_mul_natCast hv0, ← mul_pow]
    refine pow_le_pow_left₀ (by linarith [log_nonneg hv]) ?_ m
    rw [add_mul, one_mul, one_div_mul_eq_div]
    exact add_le_add (one_le_rpow hv hδ0.le) (log_le_rpow_div hv0 hδ0)
  refine ⟨(1 + 1 / δ) ^ m, by positivity, fun u hu => ?_⟩
  rcases hu.eq_or_lt with rfl | hu0
  · rw [zero_rpow hp.ne', zero_mul]
    positivity
  have h1u : 1 ≤ 1 + u ^ 2 := le_add_of_nonneg_right (sq_nonneg u)
  have hB : 0 ≤ (1 + 1 / δ) ^ m := by positivity
  rcases le_total u 1 with hu1 | hu1
  · rw [abs_of_nonpos (log_nonpos hu hu1), ← log_inv]
    calc u ^ p * (1 + log u⁻¹) ^ m
        ≤ u ^ p * ((1 + 1 / δ) ^ m * u⁻¹ ^ (δ * m)) :=
          mul_le_mul_of_nonneg_left (hlog ((one_le_inv₀ hu0).mpr hu1)) (by positivity)
      _ = (1 + 1 / δ) ^ m * u ^ (p - δ * m) := by
          rw [inv_rpow hu, rpow_sub hu0]
          ring
      _ ≤ (1 + 1 / δ) ^ m * (1 + u ^ 2) ^ (p / 2 + ε) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          exact (rpow_le_one hu hu1 (sub_nonneg.mpr (hδm.trans (min_le_left _ _)))).trans
            (one_le_rpow h1u (by positivity))
  · rw [abs_of_nonneg (log_nonneg hu1)]
    calc u ^ p * (1 + log u) ^ m
        ≤ u ^ p * ((1 + 1 / δ) ^ m * u ^ (δ * m)) :=
          mul_le_mul_of_nonneg_left (hlog hu1) (by positivity)
      _ = (1 + 1 / δ) ^ m * (u ^ 2) ^ ((p + δ * m) / 2) := by
          rw [← rpow_natCast_mul hu, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
            rpow_add hu0]
          ring
      _ ≤ (1 + 1 / δ) ^ m * (1 + u ^ 2) ^ (p / 2 + ε) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          refine (rpow_le_rpow (sq_nonneg u) (by linarith) (by positivity)).trans
            (rpow_le_rpow_of_exponent_le h1u ?_)
          linarith [hδm.trans (min_le_right p (2 * ε))]

end EpsilonEridani
