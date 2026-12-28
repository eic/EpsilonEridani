/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Tactic.Abel

/-!
# Self-adjoint elements as differences of nonnegative elements

This file extends `Mathlib.Algebra.Order.Star.Basic`. In a unital star-ordered ring in which `2` is
invertible, every self-adjoint element is a difference of two squares of self-adjoint elements, so
the ring satisfies `SelfAdjointDecompose`. No norm or functional calculus is needed. With this
class, Mathlib shows that a positive linear map over `ℂ` commutes with `star`.

## Main results

* `SelfAdjointDecompose.of_invertible_two`: a unital star-ordered ring with `2` invertible
  satisfies `SelfAdjointDecompose`.
-/

public section

/-- In a unital star-ordered ring with `2` invertible, a self-adjoint `a` is the difference
`((1 + a) / 2) ^ 2 - ((1 - a) / 2) ^ 2` of nonnegative elements. -/
theorem SelfAdjointDecompose.of_invertible_two {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Invertible (2 : A)] : SelfAdjointDecompose A where
  exists_nonneg_sub_nonneg {a} ha := by
    refine ⟨star (⅟2 * (1 + a)) * (⅟2 * (1 + a)), star (⅟2 * (1 - a)) * (⅟2 * (1 - a)),
      star_mul_self_nonneg _, star_mul_self_nonneg _, ?_⟩
    have h : a * ⅟2 = ⅟2 * a := (Commute.ofNat_right a 2).invOf_right.eq
    have h2 : (⅟2 : A) + ⅟2 = 1 := by rw [← two_mul, mul_invOf_self]
    have hs : star (⅟2 : A) = ⅟2 := by simp [star_invOf]
    calc a = (⅟2 + ⅟2) * ((⅟2 + ⅟2) * a) := by simp [h2]
      _ = _ := by
        simp only [star_mul, star_add, star_sub, ha.star_eq, hs, add_mul, sub_mul,
          mul_add, mul_sub, mul_one, ← mul_assoc, h]
        simp only [mul_assoc, h]
        abel
