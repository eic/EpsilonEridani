/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Circle integrals of continuous linear maps

## Main statement

* `ContinuousLinearMap.circleIntegral_apply`: the circle integral of a circle integrable family of
  continuous linear maps is evaluated under the integral sign, the analogue for circle integrals of
  `ContinuousLinearMap.intervalIntegral_apply`.
-/

public section

/-- If a family `g` of continuous linear maps is circle integrable on `C(c, R)`, then the value at
`v` of its circle integral is the circle integral of its values at `v`. -/
theorem ContinuousLinearMap.circleIntegral_apply {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] {g : ℂ → H →L[𝕜] E} {c : ℂ} {R : ℝ} (hg : CircleIntegrable g c R) (v : H) :
    (∮ z in C(c, R), g z) v = ∮ z in C(c, R), g z v := by
  simp only [circleIntegral]
  rw [ContinuousLinearMap.intervalIntegral_apply hg.out]
  simp only [smul_apply]
