/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Circle.IntegralExtensions

/-!
# Circle Laurent coefficients of a function valued in continuous linear maps

## Main statement

* `ContinuousLinearMap.circleLaurentCoeff_apply`: the circle Laurent coefficients of a circle
  integrable function valued in continuous linear maps are evaluated at a vector by evaluating the
  function.
-/

public section

open Metric TauCeti

/-- If `g` is circle integrable on `C(c, R)`, with values in the continuous linear maps, then the
value at `v` of a circle Laurent coefficient of `g` is the coefficient of `z ↦ g z v`. -/
theorem ContinuousLinearMap.circleLaurentCoeff_apply {𝕜 E H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {g : ℂ → H →L[𝕜] E} {c : ℂ} {R : ℝ}
    (hg : CircleIntegrable g c R) (n : ℤ) (v : H) :
    circleLaurentCoeff g c R n v = circleLaurentCoeff (fun z ↦ g z v) c R n := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp only [circleLaurentCoeff_radius_zero, zero_apply]
  · have hc : c ∉ sphere c |R| := by simpa [eq_comm] using hR
    simp only [circleLaurentCoeff_def, smul_apply,
      ContinuousLinearMap.circleIntegral_apply (hg.sub_zpow_smul (-n - 1) hc)]
