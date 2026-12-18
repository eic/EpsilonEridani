/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Abel

/-!
# Splitting a vanishing product by conjugation with a unit

Conjugation by a unit `e` of a ring fixes the elements commuting with `e` and negates those
anticommuting with it. If `P` commutes with `e`, a vanishing product `P * (y + x) = 0` with `y`
commuting and `x` anticommuting with `e` is therefore conjugated to `P * (y - x) = 0`, and in a
ring without additive torsion the two parts vanish separately. Repeated with several pairwise
anticommuting units, this is how linear independence of products of Clifford generators is
proved.

## Main results

* `IsUnit.mul_add_eq_zero_iff_of_commute`: for a unit `e` commuting with `P` and `y` and
  anticommuting with `x`, `P * (y + x) = 0 ↔ P * y = 0 ∧ P * x = 0`.
-/

public section

variable {A : Type*} [Ring A] [HasUniqueDiv A] {P e x y : A}

/-- **The parity split.** For a unit `e` commuting with `P` and `y` and anticommuting with `x`,
the product `P * (y + x)` vanishes exactly when `P * y` and `P * x` both do: conjugation by `e`
turns `P * (y + x)` into `P * (y - x)`. -/
theorem IsUnit.mul_add_eq_zero_iff_of_commute (he : IsUnit e) (hP : Commute P e)
    (hy : Commute y e) (hx : x * e = -(e * x)) :
    P * (y + x) = 0 ↔ P * y = 0 ∧ P * x = 0 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [mul_add, h₁, h₂, add_zero]⟩
  obtain ⟨u, rfl⟩ := he
  -- conjugating by `u` fixes `y` and negates `x`
  have hconj : (u : A) * (y + x) * ↑u⁻¹ = y - x := by
    have hx' : (u : A) * x = -(x * u) := by rw [hx, neg_neg]
    rw [mul_add, add_mul, ← hy.eq, hx', neg_mul, mul_assoc y,
      mul_assoc x, Units.mul_inv, mul_one, mul_one, ← sub_eq_add_neg]
  have hsub : P * (y - x) = 0 := by
    rw [← hconj, ← mul_assoc, ← mul_assoc, hP.eq, mul_assoc (u : A), h, mul_zero, zero_mul]
  have hy' : 2 • (P * y) = 0 := by
    have h₂ := congrArg₂ (· + ·) h hsub
    rw [add_zero, mul_add, mul_sub] at h₂
    rw [← h₂, two_nsmul]
    abel
  have hy'' : P * y = 0 := (nsmul_eq_zero_iff_right two_ne_zero).1 hy'
  exact ⟨hy'', by rwa [mul_add, hy'', zero_add] at h⟩
