/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Extensions of the absolute-value order lemmas

Elementary order bounds in a linearly ordered ring or field, expressed through the absolute
value. The denominator `1 - a²` is positive in the range `|a| < 1` and non-zero away from
`|a| = 1`, and the ratio of the difference of two positive elements to their sum is less than
one in absolute value.

Such bounds control the light-cone momentum fractions of parton kinematics, where `a` is a
skewness `ξ`: `1 - ξ²` is the denominator of the minimal momentum transfer of off-forward parton
distributions at skewness `ξ`, and a skewness read off two positive plus-components is a ratio
of the second kind.

## Main results

* `one_sub_sq_ne_zero`: `1 - a ^ 2 ≠ 0` away from `|a| = 1`.
* `one_sub_sq_pos`: `0 < 1 - a ^ 2` in the range `|a| < 1`.
* `abs_sub_div_add_lt_one`: `|(a - b) / (a + b)| < 1` for `0 < a` and `0 < b`.
-/

public section

variable {α : Type*}

section LinearOrderedRing

variable [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- `1 - a²` is non-zero away from `|a| = 1`. -/
lemma one_sub_sq_ne_zero {a : α} (h : |a| ≠ 1) : 1 - a ^ 2 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (sq_ne_one_iff.mpr
    ⟨fun h' => h (by simp [h']), fun h' => h (by simp [h'])⟩))

/-- `1 - a²` is positive in the range `|a| < 1`. -/
lemma one_sub_sq_pos {a : α} (h : |a| < 1) : 0 < 1 - a ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one a).mpr h)

end LinearOrderedRing

section LinearOrderedField

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The ratio of the difference of two positive elements to their sum is less than one in
absolute value. -/
lemma abs_sub_div_add_lt_one {a b : α} (ha : 0 < a) (hb : 0 < b) : |(a - b) / (a + b)| < 1 := by
  have h : 0 < a + b := add_pos ha hb
  rw [abs_lt, lt_div_iff₀ h, div_lt_one h]
  constructor <;> linarith

end LinearOrderedField
