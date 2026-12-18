/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Analyticity of `Real.sinc`

Mathlib proves that `Real.sinc` is continuous (`Real.continuous_sinc`). Since `sinc` is the slope
function `dslope sin 0` (`Real.sinc_eq_dslope`) and `dslope` preserves analyticity
(`AnalyticAt.dslope`), `sinc` is real analytic on the whole line
(`Real.analyticAt_sinc`). The same identification gives `x * sinc x = sin x` on
the whole line, the origin included (`Real.mul_sinc`), and with it the double-angle identity
`cos (2 * x) = 1 - 2 * x ^ 2 * sinc x ^ 2`
(`Real.cos_two_mul_eq_one_sub_two_mul_sq_mul_sinc_sq`). The squared form
`x ^ 2 * sinc y ^ 2 ≤ x ^ 2` of the bound `|sinc| ≤ 1` is `Real.sq_mul_sinc_sq_le_sq`.
-/

@[expose] public section

namespace Real

/-- `Real.sinc` is real analytic at every point. -/
@[fun_prop]
theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  rw [sinc_eq_dslope]
  exact analyticAt_sin.dslope 0

/-- `x * sinc x = sin x` for every real `x`, including `x = 0`. -/
@[simp]
theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  simpa [sinc_eq_dslope] using sub_smul_dslope sin 0 x

/-- The double-angle formula for `cos`, with the sine written through `sinc`: since
`x * sinc x = sin x` (`Real.mul_sinc`), one has `1 - cos (2 * x) = 2 * x ^ 2 * sinc x ^ 2`. -/
theorem cos_two_mul_eq_one_sub_two_mul_sq_mul_sinc_sq (x : ℝ) :
    cos (2 * x) = 1 - 2 * x ^ 2 * sinc x ^ 2 := by
  rw [cos_two_mul_eq_one_sub, ← mul_sinc]
  ring

/-- The squared form of `|sinc y| ≤ 1` (`Real.abs_sinc_le_one`): `x ^ 2 * sinc y ^ 2 ≤ x ^ 2`. -/
theorem sq_mul_sinc_sq_le_sq (x y : ℝ) : x ^ 2 * sinc y ^ 2 ≤ x ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _))

end Real
