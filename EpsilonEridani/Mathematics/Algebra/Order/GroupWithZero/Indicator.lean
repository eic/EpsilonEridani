/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Indicators of intervals and multiplication

Multiplication by the coordinate vanishes at zero. For a function supported on `[0, b]`,
this gives a pointwise indicator identity on `(0, b]`, useful when extending a formula
from the positive interval to the whole domain.
-/

public section

namespace EpsilonEridani

open Set

/-- For a function vanishing at `x` outside `[0, b]`, the product `x * F x` agrees
with its indicator on `(0, b]`, including at `x = 0`. -/
theorem mul_eq_indicator_Ioc_of_eq_zero {R : Type*} [LinearOrder R] [MulZeroClass R]
    (F : R → R) (x : R) {b : R} (hF : x < 0 ∨ b < x → F x = 0) :
    x * F x = (Ioc 0 b).indicator (fun z => z * F z) x := by
  symm
  apply Set.indicator_apply_eq_self.mpr
  intro hx
  rcases lt_trichotomy x 0 with hneg | heq | hpos
  · rw [hF (Or.inl hneg), mul_zero]
  · rw [heq, zero_mul]
  · have hgt : b < x := lt_of_not_ge fun h => hx ⟨hpos, h⟩
    rw [hF (Or.inr hgt), mul_zero]

end EpsilonEridani
