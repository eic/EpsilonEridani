/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Data.Nat.Cast.Basic
public import Mathlib.Data.Int.Cast.Basic

/-!
# Non-integers avoid the nonpositive integers

The poles of `Γ` and of the digamma function are the points `-m` with `m : ℕ`, and the regularity
lemmas for these functions take the hypothesis `∀ m : ℕ, a ≠ -m`. Reflection formulas, which relate
the values at `a` and at `1 - a`, are instead stated for `a` that is not an integer. This file
derives the first hypothesis, at both `a` and `1 - a`, from the second.

## Main statements

* `TauCeti.ne_neg_natCast_of_forall_ne_intCast`: a non-integer is off `−ℕ`.
* `TauCeti.one_sub_ne_neg_natCast_of_forall_ne_intCast`: if `a` is a non-integer, then `1 - a` is
  off `−ℕ`.
-/

public section

namespace TauCeti

/-- In an additive group with one, an element that is not an integer is not of the form `−m` for a
natural number `m`. -/
theorem ne_neg_natCast_of_forall_ne_intCast {R : Type*} [AddGroupWithOne R] {a : R}
    (ha : ∀ n : ℤ, a ≠ n) (m : ℕ) : a ≠ -m := fun h ↦
  ha (-m) (by rw [h, Int.cast_neg, Int.cast_natCast])

/-- In an additive commutative group with one, if `a` is not an integer then its reflection `1 - a`
is not of the form `−m` for a natural number `m`. -/
theorem one_sub_ne_neg_natCast_of_forall_ne_intCast {R : Type*} [AddCommGroupWithOne R] {a : R}
    (ha : ∀ n : ℤ, a ≠ n) (m : ℕ) : 1 - a ≠ -m := fun h ↦
  ha (1 + m) (by rw [Int.cast_add, Int.cast_one, Int.cast_natCast, ← sub_neg_eq_add, ← h,
    sub_sub_cancel])

end TauCeti
