/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues

/-!
# Reciprocal powers of the positive half-integers

Tau Ceti's polygamma series and special values at `1/2` give the sum `(2 ^ k - 1) ζ(k)`
of the real series `∑ₙ 1 / (n + 1/2) ^ k` for integers `k ≥ 2`.
-/

public section

open Complex

namespace EpsilonEridani

/-- The sum of reciprocal powers of the positive half-integers for an exponent `k ≥ 2`. -/
theorem hasSum_one_div_nat_add_half_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 / 2 : ℝ) ^ k) ((2 ^ k - 1) * (riemannZeta k).re) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h := hasSum_polygamma hm (z := 1 / 2) (ne_neg_natCast_of_re_pos (by norm_num))
  rw [polygamma_apply_one_half hm] at h
  let c : ℂ := (-1) ^ (m + 1) * (m.factorial : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
  -- Cancel the common polygamma factor before taking real parts.
  have hcomplex : HasSum (fun n : ℕ ↦ 1 / (n + 1 / 2 : ℂ) ^ (m + 1))
      ((2 ^ (m + 1) - 1) * riemannZeta (m + 1)) := by
    convert h.div_const c using 1
    · ext n
      rw [← div_mul_eq_div_div_swap, div_mul_eq_div_div, div_self hc]
    · rw [mul_assoc c, mul_div_cancel_left₀ _ hc]
  have h' : HasSum (fun n : ℕ ↦ ((1 / (n + 1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ))
      (((2 ^ (m + 1) - 1 : ℝ) : ℂ) * riemannZeta (m + 1)) := by
    simpa only [ofReal_div, ofReal_one, ofReal_add, ofReal_natCast, ofReal_pow, ofReal_sub,
      ofReal_ofNat] using hcomplex
  simpa only [Nat.cast_add, Nat.cast_one, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    using hasSum_re h'

end EpsilonEridani
