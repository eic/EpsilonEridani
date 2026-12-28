/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Circle integrals of a continuously differentiable family

Mathlib's `Mathlib.Analysis.Calculus.ParametricCircleIntegral` differentiates
`x ↦ ∮ z in C(c, R), f x z` under the integral sign from a pointwise bound on the derivative of the
integrand. When `(x, z) ↦ f x z` is jointly continuously differentiable no bound has to be supplied,
since the circle is compact. This file states that case, the analogue for circle integrals of
`intervalIntegral.hasFDerivAt_integral_of_contDiffOn` and
`ContDiffOn.parametric_intervalIntegral`.

## Main statements

* `hasFDerivAt_circleIntegral_of_contDiffOn`: the derivative of the circle integral of a `C¹` family
  is the circle integral of the derivative in the parameter.
* `ContDiffOn.parametric_circleIntegral`: the circle integral of a `C^n` family is `C^n`.
* `ContinuousLinearMap.circleIntegral_apply`: the circle integral of a family of continuous linear
  maps is evaluated under the integral sign. It turns the first statement into one about
  directional derivatives.
-/

public section

open Metric Real Set Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {f : H → ℂ → E} {c : ℂ} {R : ℝ} {u : Set H}

/-- The integrand of the interval integral that defines `∮ z in C(c, R), f x z` is as smooth in the
parameter and the angle as `f` is on the circle. -/
private theorem contDiffOn_deriv_circleMap_smul {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f.uncurry (u ×ˢ sphere c |R|)) (t : Set ℝ) :
    ContDiffOn ℝ n (Function.uncurry fun x θ ↦ deriv (circleMap c R) θ • f x (circleMap c R θ))
      (u ×ˢ t) := by
  have hc : ContDiff ℝ n fun p : H × ℝ ↦ circleMap c R p.2 :=
    (contDiff_circleMap c R).comp contDiff_snd
  have hd : ContDiff ℝ n fun p : H × ℝ ↦ deriv (circleMap c R) p.2 := by
    simp only [deriv_circleMap]
    exact ((contDiff_circleMap 0 R).comp contDiff_snd).mul contDiff_const
  exact hd.contDiffOn.smul (hf.comp (contDiff_fst.prodMk hc).contDiffOn
    fun p hp ↦ ⟨hp.1, circleMap_mem_sphere' c R p.2⟩)

/-- **Differentiation under a circle integral.** If `(x, z) ↦ f x z` is continuously differentiable
on `u × C(c, R)` for a neighbourhood `u` of `x₀`, then the derivative of `x ↦ ∮ z in C(c, R), f x z`
at `x₀` is the circle integral of the derivative of `f` in the parameter. -/
theorem hasFDerivAt_circleIntegral_of_contDiffOn {x₀ : H} (hu : u ∈ 𝓝 x₀)
    (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ sphere c |R|)) :
    HasFDerivAt (fun x ↦ ∮ z in C(c, R), f x z)
      (∮ z in C(c, R), fderiv ℝ (fun x ↦ f x z) x₀) x₀ := by
  have hd (θ : ℝ) : DifferentiableAt ℝ (fun x ↦ f x (circleMap c R θ)) x₀ :=
    ((hf.comp (contDiff_prodMk_left (circleMap c R θ)).contDiffOn
      fun x hx ↦ ⟨hx, circleMap_mem_sphere' c R θ⟩).contDiffAt hu).differentiableAt one_ne_zero
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    hu (contDiffOn_deriv_circleMap_smul hf (uIcc 0 (2 * π)))
  simp only [fderiv_fun_const_smul (hd _)] at h
  exact h

/-- **Smoothness of a circle integral in a parameter.** If `(x, z) ↦ f x z` is `C^n` on
`u × C(c, R)` with `u` open, then `x ↦ ∮ z in C(c, R), f x z` is `C^n` on `u`. -/
theorem ContDiffOn.parametric_circleIntegral {n : ℕ∞} (hu : IsOpen u)
    (hf : ContDiffOn ℝ n f.uncurry (u ×ˢ sphere c |R|)) :
    ContDiffOn ℝ n (fun x ↦ ∮ z in C(c, R), f x z) u :=
  (contDiffOn_deriv_circleMap_smul hf _).parametric_intervalIntegral hu

/-- The value at `v` of a circle integral of continuous `ℝ`-linear maps is the circle integral of
their values at `v`. -/
theorem ContinuousLinearMap.circleIntegral_apply {g : ℂ → H →L[ℝ] E} (hg : CircleIntegrable g c R)
    (v : H) : (∮ z in C(c, R), g z) v = ∮ z in C(c, R), g z v := by
  simp only [circleIntegral]
  rw [ContinuousLinearMap.intervalIntegral_apply hg.out]
  simp only [smul_apply]
