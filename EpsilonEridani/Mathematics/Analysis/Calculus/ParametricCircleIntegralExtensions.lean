/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ProdExtensions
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

* `hasFDerivAt_circleIntegral_smul_of_contDiffOn`: the derivative of the circle integral of a `C¹`
  family times a continuous weight is the circle integral of the weight times the derivative in the
  parameter.
* `hasFDerivAt_circleIntegral_of_contDiffOn`: the derivative of the circle integral of a `C¹` family
  is the circle integral of the derivative in the parameter.
* `ContDiffOn.parametric_circleIntegral`: the circle integral of a `C^n` family is `C^n`.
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

/-- **Differentiation under a weighted circle integral.** If `(x, z) ↦ f x z` is continuously
differentiable on `u × C(c, R)` for a neighbourhood `u` of `x₀`, and the weight `g` is continuous on
the circle, then the derivative of `x ↦ ∮ z in C(c, R), g z • f x z` at `x₀` is the circle integral
of `g` times the derivative of `f` in the parameter. -/
theorem hasFDerivAt_circleIntegral_smul_of_contDiffOn {g : ℂ → ℂ} {x₀ : H} (hu : u ∈ 𝓝 x₀)
    (hg : ContinuousOn g (sphere c |R|)) (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ sphere c |R|)) :
    HasFDerivAt (fun x ↦ ∮ z in C(c, R), g z • f x z)
      (∮ z in C(c, R), g z • fderiv ℝ (fun x ↦ f x z) x₀) x₀ := by
  have hd {x : H} (hx : x ∈ interior u) (θ : ℝ) :
      DifferentiableAt ℝ (fun x ↦ f x (circleMap c R θ)) x :=
    hf.differentiableAt_uncurry_right (mem_interior_iff_mem_nhds.1 hx)
      (circleMap_mem_sphere' c R θ) one_ne_zero
  have hweight : Continuous fun θ ↦ deriv (circleMap c R) θ * g (circleMap c R θ) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).mul
      (hg.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere' c R))
  have hmaps : MapsTo (fun x : H × ℝ ↦ (x.1, circleMap c R x.2)) (interior u ×ˢ uIcc 0 (2 * π))
      (interior u ×ˢ sphere c |R|) := fun x hx ↦ ⟨hx.1, circleMap_mem_sphere' c R x.2⟩
  have hcircle : Continuous fun x : H × ℝ ↦ (x.1, circleMap c R x.2) := by fun_prop
  have hf' : ContDiffOn ℝ (0 + 1) f.uncurry (interior u ×ˢ sphere c |R|) := by
    simpa using hf.mono (prod_mono_left interior_subset)
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (μ := MeasureTheory.volume) (interior_mem_nhds.2 hu)
    (f := fun x θ ↦ (deriv (circleMap c R) θ * g (circleMap c R θ)) • f x (circleMap c R θ))
    ((hweight.comp continuous_snd).continuousOn.smul
      (hf'.continuousOn.comp hcircle.continuousOn hmaps))
    (fun θ _ x hx ↦ ((hd hx θ).const_smul _).differentiableWithinAt)
    (((hweight.comp continuous_snd).continuousOn.smul
      ((hf'.fderiv_left isOpen_interior).continuousOn.comp hcircle.continuousOn hmaps)).congr
        fun x hx ↦ fderiv_fun_const_smul (hd hx.1 x.2) _)
  simp only [fderiv_fun_const_smul (hd (mem_interior_iff_mem_nhds.2 hu) _)] at h
  simpa only [circleIntegral, smul_smul] using h

/-- **Differentiation under a circle integral.** If `(x, z) ↦ f x z` is continuously differentiable
on `u × C(c, R)` for a neighbourhood `u` of `x₀`, then the derivative of `x ↦ ∮ z in C(c, R), f x z`
at `x₀` is the circle integral of the derivative of `f` in the parameter. -/
theorem hasFDerivAt_circleIntegral_of_contDiffOn {x₀ : H} (hu : u ∈ 𝓝 x₀)
    (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ sphere c |R|)) :
    HasFDerivAt (fun x ↦ ∮ z in C(c, R), f x z)
      (∮ z in C(c, R), fderiv ℝ (fun x ↦ f x z) x₀) x₀ := by
  simpa only [one_smul] using
    hasFDerivAt_circleIntegral_smul_of_contDiffOn (g := fun _ ↦ 1) hu continuousOn_const hf

/-- **Smoothness of a circle integral in a parameter.** If `(x, z) ↦ f x z` is `C^n` on
`u × C(c, R)` with `u` open, then `x ↦ ∮ z in C(c, R), f x z` is `C^n` on `u`. -/
theorem ContDiffOn.parametric_circleIntegral {n : ℕ∞} (hu : IsOpen u)
    (hf : ContDiffOn ℝ n f.uncurry (u ×ˢ sphere c |R|)) :
    ContDiffOn ℝ n (fun x ↦ ∮ z in C(c, R), f x z) u :=
  (contDiffOn_deriv_circleMap_smul hf _).parametric_intervalIntegral hu
