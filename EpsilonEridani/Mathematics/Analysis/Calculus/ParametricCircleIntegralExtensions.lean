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
# Circle integrals of a family with a continuous parameter derivative

Mathlib's `Mathlib.Analysis.Calculus.ParametricCircleIntegral` differentiates
`x ↦ ∮ z in C(c, R), f x z` under the integral sign from an integrable bound on the derivative of
the integrand. When `f` and its derivative in the parameter are jointly continuous no bound has to
be supplied, since the circle is compact. This file states that case, the analogue for circle
integrals of `intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv`,
`intervalIntegral.hasFDerivAt_integral_of_contDiffOn` and `ContDiffOn.parametric_intervalIntegral`.
The rule for a jointly continuous derivative holds over `ℝ` or `ℂ`, those for a jointly smooth
family over `ℝ`. The derivatives are stated with a continuous weight on the circle, such as the
kernel of Cauchy's integral formula or of a Laurent coefficient.

## Main statements

* `EpsilonEridani.hasFDerivAt_circleIntegral_smul_of_continuousOn_fderiv`: the derivative of the
  weighted circle integral is the weighted circle integral of the parameter derivative, if the
  family is jointly continuous, differentiable in the parameter, and has a jointly continuous
  parameter derivative, for the parameter in a neighbourhood of the given one.
* `EpsilonEridani.hasFDerivAt_circleIntegral_smul_of_contDiffOn`: the real derivative of the
  weighted circle integral of a family that is jointly `C¹` over `ℝ`, for a real parameter space.
* `ContDiffOn.deriv_circleMap_smul`: the integrand of the interval integral that defines the circle
  integral of a family is as smooth, in the parameter and the angle, as the family is on the circle.
* `ContDiffOn.parametric_circleIntegral`: on an open set of parameters, the circle integral of a
  `C^n` family is `C^n`.
-/

public section

open Metric Real Set Topology

namespace EpsilonEridani

/-- **Differentiation under a weighted circle integral.** Let `u` be a neighbourhood of `x₀`.
Suppose that `(x, z) ↦ f x z` is continuous on `u × C(c, R)`, that `x ↦ f x z` is differentiable on
`u` for every `z` on the circle, with a derivative that is continuous on `u × C(c, R)`, and that the
weight `g` is continuous on the circle. Then the derivative of `x ↦ ∮ z in C(c, R), g z • f x z` at
`x₀` is the circle integral of `g` times the derivative of `f` in the parameter. -/
theorem hasFDerivAt_circleIntegral_smul_of_continuousOn_fderiv {𝕜 E H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {f : H → ℂ → E} {c : ℂ} {R : ℝ} {u : Set H}
    {g : ℂ → ℂ} {x₀ : H} (hu : u ∈ 𝓝 x₀) (hg : ContinuousOn g (sphere c |R|))
    (hf : ContinuousOn f.uncurry (u ×ˢ sphere c |R|))
    (hd : ∀ z ∈ sphere c |R|, DifferentiableOn 𝕜 (fun x ↦ f x z) u)
    (hf' : ContinuousOn (fun x : H × ℂ ↦ fderiv 𝕜 (fun y ↦ f y x.2) x.1) (u ×ˢ sphere c |R|)) :
    HasFDerivAt (fun x ↦ ∮ z in C(c, R), g z • f x z)
      (∮ z in C(c, R), g z • fderiv 𝕜 (fun x ↦ f x z) x₀) x₀ := by
  have hdiff {x : H} (hx : x ∈ interior u) (θ : ℝ) :
      DifferentiableAt 𝕜 (fun x ↦ f x (circleMap c R θ)) x :=
    (hd _ (circleMap_mem_sphere' c R θ)).differentiableAt (mem_interior_iff_mem_nhds.1 hx)
  have hweight : Continuous fun θ ↦ deriv (circleMap c R) θ * g (circleMap c R θ) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).mul
      (hg.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere' c R))
  have hmaps : MapsTo (fun x : H × ℝ ↦ (x.1, circleMap c R x.2)) (interior u ×ˢ uIcc 0 (2 * π))
      (u ×ˢ sphere c |R|) := fun x hx ↦ ⟨interior_subset hx.1, circleMap_mem_sphere' c R x.2⟩
  have hcircle : Continuous fun x : H × ℝ ↦ (x.1, circleMap c R x.2) := by fun_prop
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := 𝕜)
    (μ := MeasureTheory.volume) (interior_mem_nhds.2 hu)
    (f := fun x θ ↦ (deriv (circleMap c R) θ * g (circleMap c R θ)) • f x (circleMap c R θ))
    ((hweight.comp continuous_snd).continuousOn.smul (hf.comp hcircle.continuousOn hmaps))
    (fun θ _ x hx ↦ ((hdiff hx θ).const_smul _).differentiableWithinAt)
    (((hweight.comp continuous_snd).continuousOn.smul
      (hf'.comp hcircle.continuousOn hmaps)).congr
        fun x hx ↦ fderiv_fun_const_smul (hdiff hx.1 x.2) _)
  simp only [fderiv_fun_const_smul (hdiff (mem_interior_iff_mem_nhds.2 hu) _)] at h
  simpa only [circleIntegral, smul_smul] using h

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {f : H → ℂ → E} {c : ℂ} {R : ℝ} {u : Set H}

/-- **Differentiation under a weighted circle integral, for a `C¹` family.** If `(x, z) ↦ f x z` is
continuously differentiable over `ℝ` on `u × C(c, R)` for a neighbourhood `u` of `x₀`, and the
weight `g` is continuous on the circle, then the real derivative of
`x ↦ ∮ z in C(c, R), g z • f x z` at `x₀` is the circle integral of `g` times the real derivative of
`f` in the parameter. -/
theorem hasFDerivAt_circleIntegral_smul_of_contDiffOn {g : ℂ → ℂ} {x₀ : H} (hu : u ∈ 𝓝 x₀)
    (hg : ContinuousOn g (sphere c |R|)) (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ sphere c |R|)) :
    HasFDerivAt (fun x ↦ ∮ z in C(c, R), g z • f x z)
      (∮ z in C(c, R), g z • fderiv ℝ (fun x ↦ f x z) x₀) x₀ := by
  have hf' := hf.mono (prod_mono_left interior_subset)
  obtain ⟨hd, hcont⟩ := hf'.differentiableOn_and_continuousOn_fderiv_left isOpen_interior
  exact hasFDerivAt_circleIntegral_smul_of_continuousOn_fderiv (interior_mem_nhds.2 hu) hg
    hf'.continuousOn hd hcont

end EpsilonEridani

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

/-- **Smoothness of a circle integral in a parameter.** If `(x, z) ↦ f x z` is `C^n` on
`u × C(c, R)` with `u` open, then `x ↦ ∮ z in C(c, R), f x z` is `C^n` on `u`. -/
theorem ContDiffOn.parametric_circleIntegral {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : H → ℂ → E} {c : ℂ} {R : ℝ} {u : Set H} {n : ℕ∞}
    (hu : IsOpen u) (hf : ContDiffOn ℝ n f.uncurry (u ×ˢ sphere c |R|)) :
    ContDiffOn ℝ n (fun x ↦ ∮ z in C(c, R), f x z) u := by
  simpa only [circleIntegral] using
    (hf.deriv_circleMap_smul (uIcc 0 (2 * π))).parametric_intervalIntegral hu
