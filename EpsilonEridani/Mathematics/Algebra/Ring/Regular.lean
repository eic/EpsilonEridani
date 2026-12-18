/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Abel

/-!
# Splitting a vanishing product by an anticommuting element

Let `e` be an element of a ring commuting with `P` and `y` and anticommuting with `x`. Moving `e`
through the product gives `P * (y + x) * e = e * (P * (y - x))`, so when `e` is left-regular (for
instance a unit) a vanishing product `P * (y + x) = 0` forces `P * (y - x) = 0`, and in a ring
without additive torsion the two parts vanish separately. Repeated with several pairwise
anticommuting units, this is how linear independence of products of Clifford generators is
proved.

## Main results

* `IsLeftRegular.mul_add_eq_zero_iff_of_commute_of_anticommute`: for a left-regular `e` commuting
  with `P` and `y` and anticommuting with `x`, `P * (y + x) = 0 ↔ P * y = 0 ∧ P * x = 0`.
-/

public section

variable {A : Type*} [NonUnitalRing A] [HasUniqueDiv A] {P e x y : A}

/-- **The parity split.** For a left-regular `e` commuting with `P` and `y` and anticommuting
with `x`, the product `P * (y + x)` vanishes exactly when `P * y` and `P * x` both do. -/
theorem IsLeftRegular.mul_add_eq_zero_iff_of_commute_of_anticommute (he : IsLeftRegular e)
    (hP : Commute P e) (hy : Commute y e) (hx : x * e = -(e * x)) :
    P * (y + x) = 0 ↔ P * y = 0 ∧ P * x = 0 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [mul_add, h₁, h₂, add_zero]⟩
  -- moving `e` to the front flips the sign of `x`
  have h₁ : P * y * e = e * (P * y) := by rw [mul_assoc, hy.eq, ← mul_assoc, hP.eq, mul_assoc]
  have h₂ : P * x * e = -(e * (P * x)) := by
    rw [mul_assoc, hx, mul_neg, ← mul_assoc, hP.eq, mul_assoc]
  have hmove : P * (y + x) * e = e * (P * (y - x)) := by
    rw [mul_add, add_mul, h₁, h₂, mul_sub, mul_sub, sub_eq_add_neg]
  have hsub : P * (y - x) = 0 := he (by simp only [← hmove, h, zero_mul, mul_zero])
  have hy' : 2 • (P * y) = 0 := by
    have h₂ := congrArg₂ (· + ·) h hsub
    rw [add_zero, mul_add, mul_sub] at h₂
    rw [← h₂, two_nsmul]
    abel
  have hy'' : P * y = 0 := (nsmul_eq_zero_iff_right two_ne_zero).1 hy'
  exact ⟨hy'', by rwa [mul_add, hy'', zero_add] at h⟩
