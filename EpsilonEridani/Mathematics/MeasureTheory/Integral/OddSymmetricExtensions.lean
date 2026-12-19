/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OddSymmetric
public import TauCeti.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# The first moment of an even weight over a centred ball

For a weight `f` even under `x ↦ -x` and a measure invariant under negation, the first moment
`∫ x in closedBall 0 r, f x • x ∂μ` over a ball centred at the origin is zero
(`MeasureTheory.setIntegral_closedBall_smul_eq_zero`). The restriction of the measure to the ball
is again invariant under negation (`MeasureTheory.Measure.isNegInvariant_restrict`), and the
integrand `x ↦ f x • x` is odd, so this is `MeasureTheory.integral_eq_zero_of_odd`.

As for `MeasureTheory.integral_eq_zero_of_odd`, no integrability hypothesis is needed: when
`x ↦ f x • x` is not integrable on the ball, both sides are `0` by convention.
-/

public section

open Metric

namespace MeasureTheory

/-- **The first moment of an even weight over a centred ball vanishes.** For `f` even and `μ`
invariant under negation, `∫ x in closedBall 0 r, f x • x ∂μ = 0`. No integrability hypothesis is
needed. -/
theorem setIntegral_closedBall_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableNeg E] {μ : Measure E} [μ.IsNegInvariant] {f : E → ℝ}
    (hf : ∀ x, f (-x) = f x) (r : ℝ) : ∫ x in closedBall 0 r, f x • x ∂μ = 0 := by
  have : (μ.restrict (closedBall 0 r)).IsNegInvariant := Measure.isNegInvariant_restrict (by simp)
  exact integral_eq_zero_of_odd fun x ↦ by simp [hf]

end MeasureTheory
