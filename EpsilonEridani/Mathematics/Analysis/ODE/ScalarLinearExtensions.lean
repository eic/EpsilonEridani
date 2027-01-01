/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.ODE.ScalarLinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Scalar linear equations with an integrable coefficient

* `AbsolutelyContinuousOnInterval.eq_exp_integral_smul_of_ae_hasDerivAt_smul`: an absolutely
  continuous solution of `P' = g • P` almost everywhere between `a` and `b`, with a real coefficient
  `g` that is only interval integrable, satisfies `P t = exp (∫ₐᵗ g) • P a` at every `t` of
  `[[a, b]]`. TauCeti's `AbsolutelyContinuousOnInterval.eq_exp_smul_of_ae_hasDerivAt_smul` is the
  case of a constant, possibly complex, coefficient.
* `IntervalIntegrable.eq_exp_integral_smul_of_hasDerivWithinAt_smul`: the same for a solution
  differentiable within the interval at every point. TauCeti's
  `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` is this statement for a continuous
  coefficient.

A primitive of an integrable `g` is differentiable only almost everywhere, so the mean value
argument for continuous coefficients does not apply. It is replaced by the fact that an absolutely
continuous function with derivative zero almost everywhere is constant.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Integrating factor for an integrable coefficient.** Let the real coefficient `g` be interval
integrable between `a` and `b`, in either order. An absolutely continuous solution `P` of the linear
equation `P' = g • P` almost everywhere on `[[a, b]]` satisfies `P t = exp (∫ₐᵗ g) • P a` at every
`t` of `[[a, b]]`, not only at the endpoint `b`. -/
theorem _root_.AbsolutelyContinuousOnInterval.eq_exp_integral_smul_of_ae_hasDerivAt_smul
    {g : ℝ → ℝ} {P : ℝ → V} {a b : ℝ} (hP : AbsolutelyContinuousOnInterval P a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt P (g t • P t) t) :
    EqOn P (fun t => Real.exp (∫ u in a..t, g u) • P a) (uIcc a b) := by
  -- the integrating factor `exp (-∫ₐᵗ g)` is absolutely continuous
  have hE : AbsolutelyContinuousOnInterval (fun t => Real.exp (-∫ u in a..t, g u)) a b :=
    (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg.comp_of_contDiffAt
      fun _ _ => Real.contDiff_exp.contDiffAt
  -- its product with `P` has derivative zero almost everywhere, so it is constant
  have hzero : ∀ᵐ t, t ∈ uIcc a b →
      HasDerivAt (fun t => Real.exp (-∫ u in a..t, g u) • P t) 0 t := by
    filter_upwards [hg.ae_hasDerivAt_integral, hd] with t hG hPt ht
    refine ((hG ht a left_mem_uIcc).neg.exp.smul (hPt ht)).congr_deriv ?_
    module
  obtain ⟨C, hC⟩ := (hE.smul hP).const_of_ae_hasDerivAt_zero hzero
  intro t ht
  change P t = Real.exp (∫ u in a..t, g u) • P a
  have h : Real.exp (-∫ u in a..t, g u) • P t = P a := by
    simpa using (hC t ht).trans (hC a left_mem_uIcc).symm
  rw [← h, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Integrating factor for an integrable coefficient, for a differentiable solution.** If the real
coefficient `g` is interval integrable between `a` and `b`, in either order, a solution of the
linear equation `P' = g • P` within `[[a, b]]` satisfies `P t = exp (∫ₐᵗ g) • P a` at every `t` of
`[[a, b]]`. -/
theorem _root_.IntervalIntegrable.eq_exp_integral_smul_of_hasDerivWithinAt_smul {g : ℝ → ℝ}
    {P : ℝ → V} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hP : ∀ t ∈ uIcc a b, HasDerivWithinAt P (g t • P t) (uIcc a b) t) :
    EqOn P (fun t => Real.exp (∫ u in a..t, g u) • P a) (uIcc a b) := by
  have hcont : ContinuousOn P (uIcc a b) := fun t ht => (hP t ht).continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo (min a b) (max a b)) : HasDerivAt P (g t • P t) t :=
    (hP t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine (hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    (fun t ht => hderiv t ht.1)
    (hg.smul_continuousOn hcont)).eq_exp_integral_smul_of_ae_hasDerivAt_smul hg ?_
  filter_upwards [volume.ae_ne (min a b), volume.ae_ne (max a b)] with t hmin hmax ht
  exact hderiv t ⟨ht.1.lt_of_ne' hmin, ht.2.lt_of_ne hmax⟩

end EpsilonEridani
