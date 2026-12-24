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

* `TauCeti.integrableOn_upperHalfPlanePoissonKernel_smul`: for `f` integrable on a measurable set
  `s`, the Poisson integrand `P(z, x) f(x)` is integrable on `s`, for every pole `z`.
* `TauCeti.tendsto_nontangentialFilter_setIntegral_upperHalfPlanePoissonKernel_smul_of_tendsto`:
  at a Lebesgue point `x₀` of `f` interior to `s`, the Poisson integral of `f` over `s` has
  nontangential limit `f x₀` at `x₀`.
* `TauCeti.tendsto_setIntegral_upperHalfPlanePoissonKernel_mul_of_tendsto`: its form for a
  real-valued `f` along the vertical approach `x₀ + iε`, `ε → 0⁺`.
-/

public section

open Complex MeasureTheory Filter Metric Set Topology

namespace TauCeti

/-- **The Poisson integral over a set converges**: for `f` integrable on a measurable set `s`,
`x ↦ P(z, x) f(x)` is integrable on `s` for every pole `z`. -/
theorem integrableOn_upperHalfPlanePoissonKernel_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s)
    (z : ℂ) : IntegrableOn (fun x => upperHalfPlanePoissonKernel z x • f x) s :=
  (integrable_upperHalfPlanePoissonKernel_smul
    (integrable_upperHalfPlanePoissonMeasure_of_integrable (hf.integrable_indicator hs))
    z).integrableOn.congr_fun (fun x hx => by simp only [indicator_of_mem hx]) hs

/-- **Fatou's theorem for a Poisson integral over a set.** Let `f` be integrable on a measurable
set `s`, and let `x₀` be an interior point of `s` that is a Lebesgue point of `f`. Then the
Poisson integral `∫_s P(z, x) f(x) dx` tends to `f x₀` as `z → x₀` nontangentially, in cones of
any aperture `α`. -/
theorem tendsto_nontangentialFilter_setIntegral_upperHalfPlanePoissonKernel_smul_of_tendsto
    {f : ℝ → ℂ} {s : Set ℝ} {x₀ : ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s)
    (hx₀ : s ∈ 𝓝 x₀)
    (hL : Tendsto (fun r => (∫⁻ y in closedBall x₀ r, ‖f y - f x₀‖ₑ) / volume (closedBall x₀ r))
      (𝓝[>] 0) (𝓝 0)) (α : ℝ) :
    Tendsto (fun z => ∫ x in s, upperHalfPlanePoissonKernel z x • f x) (nontangentialFilter α x₀)
      (𝓝 (f x₀)) := by
  -- Extend `f` by zero off `s`; near `x₀` the extension agrees with `f`.
  have hg : Integrable (s.indicator f) upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_of_integrable (hf.integrable_indicator hs)
  have hgx₀ : s.indicator f x₀ = f x₀ := indicator_of_mem (mem_of_mem_nhds hx₀) _
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hx₀
  have hLg : Tendsto (fun r => (∫⁻ y in closedBall x₀ r, ‖s.indicator f y - s.indicator f x₀‖ₑ) /
      volume (closedBall x₀ r)) (𝓝[>] 0) (𝓝 0) := by
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    congr 1
    refine setLIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    rw [hgx₀, indicator_of_mem (hball (closedBall_subset_ball hr.2 hy))]
  have hF := tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun_of_tendsto hg hLg α
  rw [hgx₀] at hF
  refine hF.congr fun z => ?_
  rw [upperHalfPlanePoissonIntegralFun_def, ← integral_indicator hs]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Fatou's theorem for a Poisson integral over a set, along the vertical approach.** Let a
real-valued `f` be integrable on a measurable set `s`, and let `x₀` be an interior point of `s`
that is a Lebesgue point of `f`. Then `∫_s P(x₀ + iε, x) f(x) dx → f x₀` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_upperHalfPlanePoissonKernel_mul_of_tendsto {f : ℝ → ℝ} {s : Set ℝ}
    {x₀ : ℝ} (hs : MeasurableSet s) (hf : IntegrableOn f s) (hx₀ : s ∈ 𝓝 x₀)
    (hL : Tendsto (fun r => (∫⁻ y in closedBall x₀ r, ‖f y - f x₀‖ₑ) / volume (closedBall x₀ r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ x in s, upperHalfPlanePoissonKernel (x₀ + ε * I) x * f x) (𝓝[>] 0)
      (𝓝 (f x₀)) := by
  have hLc : Tendsto (fun r => (∫⁻ y in closedBall x₀ r, ‖(f y : ℂ) - f x₀‖ₑ) /
      volume (closedBall x₀ r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [← ofReal_sub, ← ofReal_norm, norm_real] using hL
  have hF := (continuous_re.tendsto _).comp <| tendsto_vertical_of_tendsto_nontangentialFilter
    one_pos
    (tendsto_nontangentialFilter_setIntegral_upperHalfPlanePoissonKernel_smul_of_tendsto
      (f := fun x => (f x : ℂ)) hs hf.ofReal hx₀ hLc 1)
  rw [ofReal_re] at hF
  refine hF.congr fun ε => ?_
  simp only [Function.comp_apply, real_smul, ← ofReal_mul, integral_complex_ofReal, ofReal_re]

end TauCeti
