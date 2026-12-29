/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Subtracted monomial moments of `1 - w` on the unit interval

The moment of the weight `1 - w` against a monomial from which the value at `w = 1` is subtracted,
as in the pairing of a plus distribution with `w ^ n`.

## Main statements

* `integral_one_sub_mul_pow_sub_one`: `∫₀¹ (1 - w) (w ^ n - 1) dw = 1 / ((n + 1) (n + 2)) - 1 / 2`.
-/

public section

namespace EpsilonEridani

/-- The subtracted monomial moment of the weight `1 - w` on the unit interval. -/
theorem integral_one_sub_mul_pow_sub_one (n : ℕ) :
    ∫ w in (0 : ℝ)..1, (1 - w) * (w ^ n - 1) = 1 / ((n + 1) * (n + 2)) - 1 / 2 := by
  have h (w : ℝ) : (1 - w) * (w ^ n - 1) = w ^ n - w ^ (n + 1) - (1 - w) := by ring
  have hi (k : ℕ) : IntervalIntegrable (fun w : ℝ => w ^ k) MeasureTheory.volume 0 1 :=
    (continuous_pow k).intervalIntegrable _ _
  simp only [h]
  rw [intervalIntegral.integral_sub ((hi n).sub (hi (n + 1)))
      ((by fun_prop : Continuous fun w : ℝ => 1 - w).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hi n) (hi (n + 1)), integral_pow, integral_pow,
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  field_simp
  ring

end EpsilonEridani
