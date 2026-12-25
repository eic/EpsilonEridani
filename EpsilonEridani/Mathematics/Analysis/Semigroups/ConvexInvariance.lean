/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
public import TauCeti.Analysis.Semigroups.Generator.Uniqueness
public import TauCeti.Analysis.Semigroups.Resolvent.Identity
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.Exponential.Convex
import EpsilonEridani.Mathematics.Analysis.Normed.Operator.LinearPMap.Yosida
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Invariant closed convex sets of a strongly continuous semigroup

Let `S` be a strongly continuous semigroup on a real Banach space `X`, with generator `A`, and let
`C ⊆ X` be closed and convex. This file proves that `C` is invariant under the semigroup,
`S t '' C ⊆ C` for every `t ≥ 0`, if and only if `C` is invariant under the scaled resolvents
`μ R(μ, A)` for every sufficiently large real `μ`.

* *Semigroup to resolvent.* For `μ > 0` beyond the growth exponent of `S`, the scaled resolvent is
  the average `μ R(μ, A) x = ∫₀^∞ μ e^{-μt} S(t) x dt` of the orbit of `x` against the exponential
  probability distribution of rate `μ`, and the average of a function with values in a closed
  convex set lies in that set (`Convex.integral_mem`).
* *Resolvent to semigroup.* The bounded operator `P - 1` with `P = μ R(μ, A)` generates the
  uniformly continuous semigroup `exp (s (P - 1)) = e^{-s} ∑ sⁿ / n! Pⁿ`, a Poisson average of the
  powers of `P`; each power maps `C` into itself, so this semigroup leaves `C` invariant
  (`Convex.mapsTo_exp_smul_sub_one`). For the Yosida approximations `A_λ` of `A - ω`, with `ω` a
  growth exponent of `S`, the rescaled exponentials `e^{ωt} exp (t A_λ)` are, up to a scalar factor
  tending to one, of the form `exp (s (P - 1))` with `s ≥ 0`
  (`LinearPMap.exp_mul_smul_exp_yosidaApproximation_subScalar`), and they converge strongly to
  `S(t)` by the Hille-Yosida theorem (`tendsto_hilleYosidaSemigroup`), so `S(t)` maps `C` into its
  closure, which is `C`.

The resolvent criterion is the form in which a pointwise constraint on an evolution equation is
checked on its generator: the constraint set is invariant under the flow exactly when the
resolvent equation `μ u - A u = μ f` has its solution `u` in the set whenever `f` is.

## Main results

* `StronglyContinuousSemigroup.smul_resolvent_apply_eq_integral_expMeasure`: the scaled resolvent
  `μ R(μ) x` as the integral of the orbit of `x` against `ProbabilityTheory.expMeasure μ`, with
  `StronglyContinuousSemigroup.integrable_realOperator_apply_expMeasure` the integrability of the
  orbit.
* `StronglyContinuousSemigroup.mapsTo_smul_resolvent`: a semigroup-invariant closed convex set is
  invariant under `μ R(μ)` for `μ > 0` beyond any growth exponent.
* `StronglyContinuousSemigroup.mapsTo_of_eventually_mapsTo_smul_resolvent`: the converse, from the
  resolvents of the generator at all large `μ`.
* `StronglyContinuousSemigroup.forall_mapsTo_iff_eventually_mapsTo_smul_resolvent`: the two
  together, as an equivalence.

All declarations about semigroups are in the namespace `TauCeti.Semigroups`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Section II.3, for the Hille-Yosida theorem and the
  Yosida approximation.
* W. Arendt et al., *One-Parameter Semigroups of Positive Operators*, Lecture Notes in Mathematics
  1184, Springer (1986), for the case of the positive cone, where the criterion says that a
  semigroup is positive exactly when its resolvents are positive for large `μ`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-- The scaled resolvent `μ R(μ) x = ∫₀^∞ μ e^{-μt} S(t) x dt` of a strongly continuous semigroup,
for `μ > 0` beyond the growth exponent `ω`, is the average of the orbit `t ↦ S(t) x` against the
exponential probability distribution `ProbabilityTheory.expMeasure μ` of rate `μ`. -/
theorem smul_resolvent_apply_eq_integral_expMeasure (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ) (hμ₀ : 0 < μ) (x : X) :
    (μ • S.resolvent hb μ hμ) x = ∫ t, S.realOperator t x ∂(expMeasure μ) := by
  simp only [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ₀, mul_smul,
    integral_smul, smul_apply, resolvent_apply]

/-- The orbit `t ↦ S(t) x` of a strongly continuous semigroup is integrable against the
exponential distribution `ProbabilityTheory.expMeasure μ` of rate `μ > 0` beyond the growth
exponent `ω`. -/
theorem integrable_realOperator_apply_expMeasure (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ) (hμ₀ : 0 < μ) (x : X) :
    Integrable (fun t ↦ S.realOperator t x) (expMeasure μ) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hμ₀]
  simp only [mul_smul]
  exact (S.integrableOn_resolvent_integrand hb μ hμ x).smul μ

/-- A closed convex set invariant under a strongly continuous semigroup is invariant under the
scaled resolvent `μ R(μ) x = ∫₀^∞ μ e^{-μt} S(t) x dt`, for every `μ > 0` beyond the growth
exponent `ω`: this integral is the average of the orbit of `x` against the exponential probability
distribution of rate `μ`. -/
theorem mapsTo_smul_resolvent [CompleteSpace X] (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {C : Set X} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hS : ∀ t, MapsTo (S t) C C) {μ : ℝ} (hμ : ω < μ) (hμ₀ : 0 < μ) :
    MapsTo ⇑(μ • S.resolvent hb μ hμ) C C := by
  have := isProbabilityMeasure_expMeasure hμ₀
  intro x hx
  rw [S.smul_resolvent_apply_eq_integral_expMeasure hb hμ hμ₀ x]
  refine hC.integral_mem hCc (Eventually.of_forall fun t ↦ ?_)
    (S.integrable_realOperator_apply_expMeasure hb hμ hμ₀ x)
  rw [realOperator_def]
  exact hS _ hx

/-- A closed convex set invariant under the scaled resolvents `μ R(μ, A)` of the generator for all
sufficiently large real `μ` is invariant under the semigroup. -/
theorem mapsTo_of_eventually_mapsTo_smul_resolvent [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {C : Set X} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hR : ∀ᶠ μ in atTop, MapsTo ⇑(μ • _root_.LinearPMap.resolvent S.generator μ) C C)
    (t : ℝ≥0) : MapsTo (S t) C C := by
  intro x hx
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨hM, hdense, hres, hpow⟩ := (hilleYosida_generation_iff S.generator M ω).1 ⟨S, rfl, hb⟩
  have hS : hilleYosidaSemigroup hM hres hpow hdense = S :=
    eq_of_generator_eq (hilleYosidaSemigroup_generator hM hres hpow hdense)
  -- The rescaled Yosida exponentials converge to the orbit `S t x`; dividing out the scalar
  -- factor `e^{t ω² / (λ + ω)} → 1` leaves points of `C`.
  have hlim := tendsto_hilleYosidaSemigroup hM hres hpow hdense t x
  rw [hS] at hlim
  have hshift : Tendsto (fun lam : ℝ ↦ lam + ω) atTop atTop :=
    tendsto_atTop_add_const_right atTop ω tendsto_id
  have hc : Tendsto (fun lam : ℝ ↦ Real.exp ((t : ℝ) * ω ^ 2 / (lam + ω))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (hshift.const_div_atTop ((t : ℝ) * ω ^ 2))
    simpa [Function.comp_def] using h
  have hlim' := (hc.inv₀ one_ne_zero).smul hlim
  rw [inv_one, one_smul] at hlim'
  refine hCc.mem_of_tendsto hlim' ?_
  filter_upwards [hshift.eventually hR, hshift.eventually (eventually_gt_atTop 0),
    hshift.eventually (eventually_gt_atTop ω)] with lam hRlam hμ₀ hμω
  have hexp := congrArg (fun T : X →L[ℝ] X ↦ T x)
    (_root_.LinearPMap.exp_mul_smul_exp_yosidaApproximation_subScalar (t := (t : ℝ)) hμ₀.ne'
      (hres _ hμω))
  simp only [smul_apply] at hexp
  rw [hexp, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  exact hC.mapsTo_exp_smul_sub_one hCc hRlam (div_nonneg (by positivity) hμ₀.le) hx

/-- **Invariance of a closed convex set under a strongly continuous semigroup.** A closed convex
set `C` is invariant under every `S t` if and only if it is invariant under the scaled resolvent
`μ R(μ, A)` of the generator `A` for all sufficiently large real `μ`. -/
theorem forall_mapsTo_iff_eventually_mapsTo_smul_resolvent [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {C : Set X} (hC : Convex ℝ C) (hCc : IsClosed C) :
    (∀ t, MapsTo (S t) C C) ↔
      ∀ᶠ μ in atTop, MapsTo ⇑(μ • _root_.LinearPMap.resolvent S.generator μ) C C := by
  refine ⟨fun hS ↦ ?_, fun hR t ↦ S.mapsTo_of_eventually_mapsTo_smul_resolvent hC hCc hR t⟩
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  filter_upwards [eventually_gt_atTop ω, eventually_gt_atTop 0] with μ hμ hμ₀
  rw [S.generator_resolvent_eq hb hμ]
  exact S.mapsTo_smul_resolvent hb hC hCc hS hμ hμ₀

end StronglyContinuousSemigroup

end TauCeti.Semigroups
