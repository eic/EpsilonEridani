/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Series

/-!
# Reciprocal powers of the positive half-integers

For integers `k ≥ 2`, the series `∑ₙ 1 / (n + 1/2) ^ k` sums to
`(2 ^ k - 1) Re ζ(k)`. The complex Hurwitz identity is
`TauCeti.complexHurwitzSeries_one_half`.
The case `k = 3` supplies the coefficient in the quadratic bounds for the BFKL contour
characteristic function.
-/

public section

open Complex

namespace EpsilonEridani

/-- The sum of reciprocal powers of the positive half-integers for an exponent `k ≥ 2`. -/
theorem hasSum_one_div_nat_add_half_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 / 2 : ℝ) ^ k) ((2 ^ k - 1) * (riemannZeta k).re) := by
  have hs : 1 < (k : ℂ).re := by
    rw [natCast_re]
    exact_mod_cast hk
  have h := TauCeti.hasSum_complexHurwitzSeries (1 / 2) hs
  rw [TauCeti.complexHurwitzSeries_one_half hs, cpow_natCast] at h
  have hcomplex : HasSum (fun n : ℕ ↦ 1 / (n + 1 / 2 : ℂ) ^ k)
      ((2 ^ k - 1) * riemannZeta k) := by
    convert h using 1
    ext n
    have hn : (n + 1 / 2 : ℂ) ≠ 0 := by
      apply ne_of_apply_ne re
      norm_num [add_re]
      positivity
    rw [← cpow_natCast (n + 1 / 2 : ℂ) k, one_div, ← cpow_neg,
      cpow_def_of_ne_zero hn, mul_comm]
  have hreal : HasSum (fun n : ℕ ↦ ((1 / (n + 1 / 2 : ℝ) ^ k : ℝ) : ℂ))
      (((2 ^ k - 1 : ℝ) : ℂ) * riemannZeta k) := by
    simpa only [ofReal_div, ofReal_one, ofReal_add, ofReal_natCast, ofReal_pow, ofReal_sub,
      ofReal_ofNat] using hcomplex
  simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using hasSum_re hreal

end EpsilonEridani
