/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith

/-!
# Extensions of the absolute-value order lemmas

Elementary order bounds in a linearly ordered ring, expressed through the absolute value. The
denominator `1 - a²` is positive in the range `|a| < 1` and non-zero away from `|a| = 1`.

Such bounds control the light-cone momentum fractions of parton kinematics, where `a` is a
skewness `ξ`: `1 - ξ²` is the denominator of the minimal momentum transfer of off-forward parton
distributions at skewness `ξ`.

## Main results

* `one_sub_sq_ne_zero`: `1 - a ^ 2 ≠ 0` away from `|a| = 1`.
* `one_sub_sq_pos`: `0 < 1 - a ^ 2` in the range `|a| < 1`.
* `mul_abs_le_of_sq_mul_sq_add_sq_le`: `k |x| ≤ f` from `k² (x² + y²) ≤ (f + g) (f - g)`, the
  form in which a `2 × 2` minor `k² (x² + y²) ≤ (f + g) (f - g)` of a positive-semidefinite
  matrix bounds one of its off-diagonal components.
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

section LinearOrderedCommRing

variable [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- From `k² (x² + y²) ≤ (f + g) (f - g)` with `0 ≤ k` and `0 ≤ f`, the bound `k |x| ≤ f`. -/
lemma mul_abs_le_of_sq_mul_sq_add_sq_le {k x y f g : α} (hk : 0 ≤ k) (hf : 0 ≤ f)
    (h : k ^ 2 * (x ^ 2 + y ^ 2) ≤ (f + g) * (f - g)) : k * |x| ≤ f := by
  refine (sq_le_sq₀ (mul_nonneg hk (abs_nonneg x)) hf).1 ?_
  rw [mul_pow, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg y), sq_nonneg g]

end LinearOrderedCommRing
