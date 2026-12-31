/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Circle integrals of continuous linear maps, and the circle parametrization of a family

## Main statements

* `ContinuousLinearMap.circleIntegral_apply`: the circle integral of a circle integrable family of
  continuous linear maps is evaluated under the integral sign, the analogue for circle integrals of
  `ContinuousLinearMap.intervalIntegral_apply`.
* `ContDiffOn.deriv_circleMap_smul`: the integrand of the interval integral that defines the circle
  integral of a family is as smooth, in the parameter and the angle, as the family is on the circle.
-/

public section

open Metric Set

/-- If a family `g` of continuous linear maps is circle integrable on `C(c, R)`, then the value at
`v` of its circle integral is the circle integral of its values at `v`. -/
theorem ContinuousLinearMap.circleIntegral_apply {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] {g : ℂ → H →L[𝕜] E} {c : ℂ} {R : ℝ} (hg : CircleIntegrable g c R) (v : H) :
    (∮ z in C(c, R), g z) v = ∮ z in C(c, R), g z v := by
  simp only [circleIntegral]
  rw [ContinuousLinearMap.intervalIntegral_apply hg.out]
  simp only [smul_apply]

/-- If `(x, z) ↦ f x z` is `C^n` on `u × C(c, R)`, then the integrand
`(x, θ) ↦ deriv (circleMap c R) θ • f x (circleMap c R θ)` of the interval integral that defines
`∮ z in C(c, R), f x z` is `C^n` on `u ×ˢ t`, for every set `t` of angles. -/
theorem ContDiffOn.deriv_circleMap_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : H → ℂ → E} {c : ℂ} {R : ℝ} {u : Set H}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f.uncurry (u ×ˢ sphere c |R|)) (t : Set ℝ) :
    ContDiffOn ℝ n (Function.uncurry fun x θ ↦ deriv (circleMap c R) θ • f x (circleMap c R θ))
      (u ×ˢ t) := by
  have hc : ContDiff ℝ n fun p : H × ℝ ↦ circleMap c R p.2 :=
    (contDiff_circleMap c R).comp contDiff_snd
  have hd : ContDiff ℝ n fun p : H × ℝ ↦ deriv (circleMap c R) p.2 := by
    simp only [deriv_circleMap]
    exact ((contDiff_circleMap 0 R).comp contDiff_snd).mul contDiff_const
  exact hd.contDiffOn.smul (hf.comp (contDiff_fst.prodMk hc).contDiffOn
    fun p hp ↦ ⟨hp.1, circleMap_mem_sphere' c R p.2⟩)
