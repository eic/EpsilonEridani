/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic

/-!
# Fatou's theorem for Poisson integrals over a set

Fatou's theorem (`TauCeti.tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun_of_tendsto`)
concerns the Poisson integral over the whole real line of a function integrable for the Poisson
measure. Integrals arising in applications often run over a set `s` only, with an integrand that is
integrable on `s` but has no meaning outside it. Extending by zero off `s` reduces this to Fatou's
theorem:

* `TauCeti.integrable_upperHalfPlanePoissonMeasure_indicator`: a function integrable on a
  measurable set `s`, extended by zero off `s`, is integrable for the Poisson measure.
* `TauCeti.tendsto_setIntegral_upperHalfPlanePoissonKernel_mul_of_tendsto`: at a Lebesgue point
  `x₀` of `f` interior to `s`, the Poisson integral of `f` over `s` tends to `f x₀` along the
  vertical approach `x₀ + iε`, `ε → 0⁺`.
-/

public section

open Complex MeasureTheory Filter Metric Set Topology

namespace TauCeti

/-- A function integrable on a measurable set `s`, extended by zero off `s`, is integrable for
the Poisson measure. -/
theorem integrable_upperHalfPlanePoissonMeasure_indicator {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {s : Set ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s) :
    Integrable (s.indicator f) upperHalfPlanePoissonMeasure :=
  integrable_upperHalfPlanePoissonMeasure_of_integrable ((integrable_indicator_iff hs).2 hf)

/-- **Fatou's theorem for a Poisson integral over a set, along the vertical approach.** Let `f` be
integrable on a measurable set `s`, and let `x₀` be an interior point of `s` that is a Lebesgue
point of `f`. Then `∫_s P(x₀ + iε, x) f(x) dx → f x₀` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_upperHalfPlanePoissonKernel_mul_of_tendsto {f : ℝ → ℝ} {s : Set ℝ}
    {x₀ : ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s) (hx₀ : s ∈ 𝓝 x₀)
    (hL : Tendsto (fun r => (∫⁻ y in closedBall x₀ r, ‖f y - f x₀‖ₑ) / volume (closedBall x₀ r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ x in s, upperHalfPlanePoissonKernel (x₀ + ε * I) x * f x) (𝓝[>] 0)
      (𝓝 (f x₀)) := by
  set g : ℝ → ℂ := s.indicator fun x => (f x : ℂ)
  have hg : Integrable g upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_indicator hs hf.ofReal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hx₀
  have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x₀ r ⊆ s := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact (closedBall_subset_ball hr.2).trans hball
  have hgx₀ : g x₀ = f x₀ := indicator_of_mem (mem_of_mem_nhds hx₀) _
  have hLg : Tendsto (fun r => (∫⁻ y in closedBall x₀ r, ‖g y - g x₀‖ₑ) /
      volume (closedBall x₀ r)) (𝓝[>] 0) (𝓝 0) := by
    refine hL.congr' (hsub.mono fun r hr => ?_)
    congr 1
    refine setLIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    have hgy : g y = f y := indicator_of_mem (hr hy) _
    rw [hgx₀, hgy, ← ofReal_sub, ← ofReal_norm, ← ofReal_norm, norm_real]
  have hF := (continuous_re.tendsto _).comp <| tendsto_vertical_of_tendsto_nontangentialFilter
    one_pos (tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun_of_tendsto hg hLg 1)
  rw [hgx₀, ofReal_re] at hF
  refine hF.congr fun ε => ?_
  rw [Function.comp_apply, re_upperHalfPlanePoissonIntegralFun hg, ← integral_indicator hs]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [g, hx]

end TauCeti
