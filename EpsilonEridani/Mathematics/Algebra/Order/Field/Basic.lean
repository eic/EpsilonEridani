/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Extensions of linearly ordered fields

A quotient `x / y` with `|x| < |y|` lies in `(-1, 1)` (`div_mem_Ioo_neg_one_one_of_abs_lt_abs`), the
domain on which `Real.artanh` inverts `Real.tanh`. In particular, the ratio of the difference of
two positive elements to their sum is less than one in absolute value
(`abs_sub_div_add_lt_one`), which bounds a skewness read off two positive plus-components.

For `0 < x` and `b * z < x` the quotient `x / z` lies outside `(0, b]`
(`div_notMem_Ioc_of_mul_lt`): in a collinear convolution, a parent momentum fraction beyond the end
of the support.

For `x ∈ (0, 1]` a bound on `|x ^ k * a|` bounds `|x ^ n * a|` for every `n ≥ k`
(`abs_pow_mul_le_of_abs_pow_mul_le`): the domination of a moment integrand passes to higher moments.
-/

public section

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- If `|x| < |y|`, then `x / y ∈ (-1, 1)`. -/
theorem div_mem_Ioo_neg_one_one_of_abs_lt_abs {x y : α} (h : |x| < |y|) :
    x / y ∈ Set.Ioo (-1) 1 := by
  rw [Set.mem_Ioo, ← abs_lt, abs_div, div_lt_one ((abs_nonneg x).trans_lt h)]
  exact h

/-- The ratio of the difference of two positive elements to their sum is less than one in
absolute value. -/
theorem abs_sub_div_add_lt_one {a b : α} (ha : 0 < a) (hb : 0 < b) :
    |(a - b) / (a + b)| < 1 :=
  abs_lt.mpr (Set.mem_Ioo.mp (div_mem_Ioo_neg_one_one_of_abs_lt_abs
    (by rw [abs_of_pos (add_pos ha hb)]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩)))

/-- For `0 < x` and `b * z < x` the quotient `x / z` lies outside `(0, b]`, whatever the sign of
`z`. -/
theorem div_notMem_Ioc_of_mul_lt {b x z : α} (hx : 0 < x) (h : b * z < x) :
    x / z ∉ Set.Ioc 0 b := by
  rintro ⟨h0, hb⟩
  have hz : 0 < z := (div_pos_iff_of_pos_left hx).mp h0
  exact h.not_ge ((div_le_iff₀ hz).mp hb)

/-- For `x ∈ (0, 1]`, a bound on `|x ^ k * a|` is a bound on `|x ^ n * a|` for every `n ≥ k`. -/
theorem abs_pow_mul_le_of_abs_pow_mul_le {x a b : α} (hx : x ∈ Set.Ioc 0 1) {k n : ℕ}
    (hkn : k ≤ n) (h : |x ^ k * a| ≤ b) : |x ^ n * a| ≤ b := by
  refine le_trans ?_ h
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le n), abs_of_nonneg (pow_nonneg hx.1.le k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.1.le hx.2 hkn) (abs_nonneg a)
