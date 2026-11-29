/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Extensions of the absolute-value order lemmas

Elementary order bounds on the real numbers that are expressed through the absolute value. The
denominator `1 - ξ²` is positive in the range `|ξ| < 1` and non-zero away from `|ξ| = 1`, and the
ratio of the difference of two positive reals to their sum is less than one in absolute value.

Such bounds control the light-cone momentum fractions of parton kinematics: `1 - ξ²` is the
denominator of the minimal momentum transfer of off-forward parton distributions at skewness `ξ`,
and a skewness read off two positive plus-components is a ratio of the second kind.

## Main results

* `Real.one_sub_sq_ne_zero`: `1 - ξ ^ 2 ≠ 0` away from `|ξ| = 1`.
* `Real.one_sub_sq_pos`: `0 < 1 - ξ ^ 2` in the range `|ξ| < 1`.
* `Real.abs_sub_div_add_lt_one`: `|(a - b) / (a + b)| < 1` for `0 < a` and `0 < b`.
-/

public section

namespace Real

/-- `1 - ξ²` is non-zero away from `|ξ| = 1`. -/
lemma one_sub_sq_ne_zero {ξ : ℝ} (hξ : |ξ| ≠ 1) : 1 - ξ ^ 2 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (sq_ne_one_iff.mpr
    ⟨fun h' => hξ (by simp [h']), fun h' => hξ (by simp [h'])⟩))

/-- `1 - ξ²` is positive in the range `|ξ| < 1`. -/
lemma one_sub_sq_pos {ξ : ℝ} (hξ : |ξ| < 1) : 0 < 1 - ξ ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ξ).mpr hξ)

/-- The ratio of the difference of two positive reals to their sum is less than one in absolute
value. -/
lemma abs_sub_div_add_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |(a - b) / (a + b)| < 1 := by
  have h : 0 < a + b := add_pos ha hb
  rw [abs_lt, lt_div_iff₀ h, div_lt_one h]
  constructor <;> linarith

end Real
