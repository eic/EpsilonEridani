/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Log.Limits

/-!
# Bounds for powers times logarithms

For `p > 0` the function `u ^ p (1 + |log u|) ^ m` vanishes at `u = 0`, and at infinity it grows
more slowly than `u ^ (p + 2 ε)` for every `ε > 0`. It is therefore bounded on the whole half-line
`u ≥ 0` by a multiple of `(1 + u ^ 2) ^ (p / 2 + ε)`. This turns the convergence of a logarithmic
moment of a weight into the convergence of a pure power moment.

The same product in the ratio `a / q` of two scales bounds the corrections to a limit `q → ∞`. The
file also compares its values at two different scales `a` and `b`.

## Main results

* `EpsilonEridani.exists_rpow_mul_one_add_abs_log_pow_le`: the bound by a larger power.
* `EpsilonEridani.rpow_mul_one_add_abs_log_pow_le_mul`: change of scale,
  `(a / q) ^ p (1 + |log (q / a)|) ^ m` is at most the same expression with `b` in place of `a`,
  times `(a / b) ^ p (1 + |log (a / b)|) ^ m`.
* `EpsilonEridani.le_mul_one_add_abs_log_pow_of_le`: a bound by a multiple of a power of
  `1 + |log t|` persists when that power is raised.
-/

public section

open Real

namespace EpsilonEridani

/-- For `p > 0` and `ε > 0`, the function `u ^ p (1 + |log u|) ^ m` is bounded on `u ≥ 0` by a
multiple of `(1 + u ^ 2) ^ (p / 2 + ε)`. -/
theorem exists_rpow_mul_one_add_abs_log_pow_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ p * (1 + |log u|) ^ m ≤ B * (1 + u ^ 2) ^ (p / 2 + ε) := by
  have hK {σ : ℝ} (hσ : 0 < σ) : 0 ≤ exp σ * m.factorial / σ ^ m := by positivity
  refine ⟨exp p * m.factorial / p ^ m + exp (2 * ε) * m.factorial / (2 * ε) ^ m,
    add_nonneg (hK hp) (hK (by positivity)), fun u hu => ?_⟩
  have h1u : 1 ≤ 1 + u ^ 2 := le_add_of_nonneg_right (sq_nonneg u)
  rcases hu.eq_or_lt with rfl | hu0
  · rw [zero_rpow hp.ne', zero_mul]
    exact mul_nonneg (add_nonneg (hK hp) (hK (by positivity))) (by positivity)
  rw [add_mul]
  rcases le_total u 1 with hu1 | hu1
  · exact (rpow_mul_one_add_abs_log_pow_le hu0 hu1 hp m).trans <|
      (le_mul_of_one_le_right (hK hp) (one_le_rpow h1u (by positivity))).trans <|
        le_add_of_nonneg_right (mul_nonneg (hK (by positivity)) (by positivity))
  · -- The bound on `(0, 1]` at `u⁻¹` controls the logarithm by `u ^ (2 ε)`.
    have hlog : (1 + |log u|) ^ m ≤ exp (2 * ε) * m.factorial / (2 * ε) ^ m * u ^ (2 * ε) := by
      have h := rpow_mul_one_add_abs_log_pow_le (inv_pos.mpr hu0) (inv_le_one_of_one_le₀ hu1)
        (show 0 < 2 * ε by positivity) m
      rwa [log_inv, abs_neg, inv_rpow hu, inv_mul_le_iff₀ (by positivity), mul_comm] at h
    refine le_add_of_nonneg_of_le (mul_nonneg (hK hp) (by positivity)) ?_
    calc u ^ p * (1 + |log u|) ^ m
        ≤ u ^ p * (exp (2 * ε) * m.factorial / (2 * ε) ^ m * u ^ (2 * ε)) := by gcongr
      _ = exp (2 * ε) * m.factorial / (2 * ε) ^ m * (u ^ 2) ^ (p / 2 + ε) := by
          rw [← rpow_natCast_mul hu, Nat.cast_ofNat, mul_add, mul_div_cancel₀ _ two_ne_zero,
            rpow_add hu0]
          ring
      _ ≤ exp (2 * ε) * m.factorial / (2 * ε) ^ m * (1 + u ^ 2) ^ (p / 2 + ε) := by
          gcongr
          linarith

/-- The product `(a / q) ^ p (1 + |log (q / a)|) ^ m` is nonnegative for `0 ≤ a` and `0 < q`. -/
theorem rpow_mul_one_add_abs_log_pow_nonneg {a q p : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (m : ℕ) :
    0 ≤ (a / q) ^ p * (1 + |log (q / a)|) ^ m :=
  mul_nonneg (rpow_nonneg (div_nonneg ha hq.le) p) (pow_nonneg (by positivity) m)

/-- **Change of scale.** For `0 ≤ a`, `0 < b` and `0 < q`, the product
`(a / q) ^ p (1 + |log (q / a)|) ^ m` is at most the same product with `b` in place of `a`, times
`(a / b) ^ p (1 + |log (a / b)|) ^ m`. -/
theorem rpow_mul_one_add_abs_log_pow_le_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (p : ℝ) (m : ℕ) :
    (a / q) ^ p * (1 + |log (q / a)|) ^ m ≤
      (b / q) ^ p * (1 + |log (q / b)|) ^ m * ((a / b) ^ p * (1 + |log (a / b)|) ^ m) := by
  have hpow : (a / q) ^ p = (b / q) ^ p * (a / b) ^ p := by
    rw [← mul_rpow (by positivity) (by positivity), mul_comm, div_mul_div_cancel₀ hb.ne']
  have hlog : 1 + |log (q / a)| ≤ (1 + |log (q / b)|) * (1 + |log (a / b)|) := by
    have h : |log (q / a)| ≤ |log (q / b)| + |log (a / b)| := by
      rcases ha.eq_or_lt with rfl | ha
      · simp
      · rw [show log (q / a) = log (q / b) - log (a / b) by
          rw [← log_div (by positivity) (by positivity), div_div_div_cancel_right₀ hb.ne']]
        exact abs_sub _ _
    nlinarith [mul_nonneg (abs_nonneg (log (q / b))) (abs_nonneg (log (a / b)))]
  calc (a / q) ^ p * (1 + |log (q / a)|) ^ m
      ≤ (a / q) ^ p * ((1 + |log (q / b)|) * (1 + |log (a / b)|)) ^ m := by gcongr
    _ = _ := by rw [hpow, mul_pow]; ring

/-- A bound `r ≤ a (1 + |log t|) ^ k` with `0 ≤ r` persists when the power `k` of the logarithm is
raised. -/
theorem le_mul_one_add_abs_log_pow_of_le {r a t : ℝ} {k k' : ℕ} (hr : 0 ≤ r)
    (h : r ≤ a * (1 + |log t|) ^ k) (hk : k ≤ k') : r ≤ a * (1 + |log t|) ^ k' := by
  have hL : 1 ≤ 1 + |log t| := le_add_of_nonneg_right (abs_nonneg _)
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (hr.trans h) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) ha)

end EpsilonEridani
