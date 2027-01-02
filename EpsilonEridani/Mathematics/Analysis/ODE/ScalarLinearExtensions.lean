/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.ODE.ScalarLinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Scalar linear equations with an integrable coefficient

* `AbsolutelyContinuousOnInterval.eqOn_exp_integral_smul_of_ae_hasDerivAt_smul`: an absolutely
  continuous solution of `P' = g • P` almost everywhere between `a` and `b`, with a coefficient
  `g` in `𝕜 = ℝ` or `ℂ` that is only interval integrable, satisfies
  `P t = exp (∫ₐᵗ g) • P a` at every `t` of `[[a, b]]`. TauCeti's
  `AbsolutelyContinuousOnInterval.eq_exp_smul_of_ae_hasDerivAt_smul` is the case of a constant
  coefficient.
* `IntervalIntegrable.eqOn_exp_integral_smul_of_hasDerivAt_smul_off_countable`: the same for a
  solution that is continuous on `[[a, b]]` and differentiable, with the equation, at every point
  of the open interval between `a` and `b` outside a countable set; no derivative is needed at the
  endpoints. TauCeti's `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` is the case of a
  continuous coefficient and a solution differentiable within the interval everywhere.

A primitive of an integrable `g` is differentiable only almost everywhere, so the mean value
argument for continuous coefficients does not apply. It is replaced by the fact that an absolutely
continuous function with derivative zero almost everywhere is constant.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]

/-- **Integrating factor for an integrable coefficient.** Let the coefficient `g`, valued in
`𝕜 = ℝ` or `ℂ`, be interval integrable between `a` and `b`, in either order. An absolutely
continuous solution `P` of the linear equation `P' = g • P` almost everywhere on `[[a, b]]`
satisfies `P t = exp (∫ₐᵗ g) • P a` at every `t` of `[[a, b]]`, not only at the endpoint `b`. -/
theorem _root_.AbsolutelyContinuousOnInterval.eqOn_exp_integral_smul_of_ae_hasDerivAt_smul
    {g : ℝ → 𝕜} {P : ℝ → V} {a b : ℝ} (hP : AbsolutelyContinuousOnInterval P a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt P (g t • P t) t) :
    EqOn P (fun t => NormedSpace.exp (∫ u in a..t, g u) • P a) (uIcc a b) := by
  -- the integrating factor `exp (-∫ₐᵗ g)` is absolutely continuous
  have hE : AbsolutelyContinuousOnInterval (fun t => NormedSpace.exp (-∫ u in a..t, g u)) a b :=
    (hg.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      fun x _ => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  -- its product with `P` has derivative zero almost everywhere, so it is constant
  have hzero : ∀ᵐ t, t ∈ uIcc a b →
      HasDerivAt (fun t => NormedSpace.exp (-∫ u in a..t, g u) • P t) 0 t := by
    filter_upwards [hg.ae_hasDerivAt_integral, hd] with t hG hPt ht
    refine (((hasFDerivAt_exp (𝕂 := ℝ) (𝔸 := 𝕜) (x := -∫ u in a..t, g u)).comp_hasDerivAt t
      (hG ht a left_mem_uIcc).neg).smul (hPt ht)).congr_deriv ?_
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
    module
  obtain ⟨C, hC⟩ := (hE.smul hP).const_of_ae_hasDerivAt_zero hzero
  intro t ht
  have h : NormedSpace.exp (-∫ u in a..t, g u) • P t = P a := by
    simpa using (hC t ht).trans (hC a left_mem_uIcc).symm
  beta_reduce
  rw [← h, smul_smul, ← NormedSpace.exp_add_of_commute (Commute.all _ _), add_neg_cancel,
    NormedSpace.exp_zero, one_smul]

/-- **Integrating factor for an integrable coefficient, for a solution differentiable off a
countable set.** If the coefficient `g`, valued in `𝕜 = ℝ` or `ℂ`, is interval integrable between
`a` and `b`, in either order, a solution of the linear equation `P' = g • P` that is continuous on
`[[a, b]]` and differentiable, with the equation, at every point of the open interval between
`a` and `b` outside a countable set `N` satisfies `P t = exp (∫ₐᵗ g) • P a` at every `t` of
`[[a, b]]`. Nothing is required of `P` at the endpoints and at the points of `N` beyond continuity:
the equation may fail there, as it does where `g` jumps. -/
theorem _root_.IntervalIntegrable.eqOn_exp_integral_smul_of_hasDerivAt_smul_off_countable
    {g : ℝ → 𝕜} {P : ℝ → V} {a b : ℝ} {N : Set ℝ} (hg : IntervalIntegrable g volume a b)
    (hcont : ContinuousOn P (uIcc a b)) (hN : N.Countable)
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ N, HasDerivAt P (g t • P t) t) :
    EqOn P (fun t => NormedSpace.exp (∫ u in a..t, g u) • P a) (uIcc a b) := by
  refine (hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hN hd
    (hg.smul_continuousOn hcont)).eqOn_exp_integral_smul_of_ae_hasDerivAt_smul hg ?_
  filter_upwards [volume.ae_ne (min a b), volume.ae_ne (max a b), hN.ae_notMem volume]
    with t hmin hmax htN ht
  exact hd t ⟨⟨ht.1.lt_of_ne' hmin, ht.2.lt_of_ne hmax⟩, htN⟩

end EpsilonEridani
