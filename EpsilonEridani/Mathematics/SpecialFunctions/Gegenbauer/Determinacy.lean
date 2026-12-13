/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Basic
public import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# Gegenbauer coefficients determine an integrable function

An integrable function on `[-1, 1]` whose integral against every Gegenbauer polynomial
`C_n^{(3/2)}` vanishes is almost everywhere zero, and likewise on the unit interval `[0, 1]` for
the polynomials `C_n^{(3/2)}(2u - 1)` of the light-cone fraction `u`. No weight and no square
integrability enter: the integrals `∫ C_n^{(3/2)}(x) f(x) dx` are finite for every integrable `f`
on the compact interval, and the polynomials `C_n^{(3/2)}` have exact degree `n`, so they span every
polynomial and the statement is the determinacy from the integrals against a spanning family of
polynomials, `EpsilonEridani.ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero`, at
`EpsilonEridani.gegenbauerThreeHalves` and at the shifted family
`EpsilonEridani.shiftedGegenbauerThreeHalvesSequence`.

This is the form of completeness used for a light-cone distribution amplitude, which is integrable
but in general not square integrable against the weight `1 / (u (1 - u))` that the Hilbert-basis
statement of `EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.UnitInterval` would need for
the quotient of the amplitude by `6 u (1 - u)`.

## Main statements

* `EpsilonEridani.ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_mul_eq_zero`: an
  integrable function on `[-1, 1]` with vanishing integrals against every `C_n^{(3/2)}` is almost
  everywhere zero there.
* `ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq_zero`:
  the same on `[0, 1]` for `C_n^{(3/2)}(2u - 1)`, and
  `ae_eq_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq`: two integrable
  functions on `[0, 1]` with equal integrals against every `C_n^{(3/2)}(2u - 1)` agree almost
  everywhere there.

## References

* `TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness`, whose weighted-`L²` completeness
  argument (`TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot`: a spanning family, the
  vanishing integrals transferred along the span, then moment determinacy) this file transposes
  to `L¹`, through `EpsilonEridani.ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero`.
-/

public section

namespace EpsilonEridani

open MeasureTheory Polynomial Set

variable {f : ℝ → ℝ} {μ : Measure ℝ}

/-- **Completeness of the Gegenbauer polynomials of index `3/2` in `L¹[-1, 1]`.** An integrable
function on `[-1, 1]` whose integral against every `C_n^{(3/2)}` vanishes is almost everywhere
zero on `[-1, 1]`. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_mul_eq_zero
    (hf : IntegrableOn f (Icc (-1) 1) μ)
    (h : ∀ n, ∫ x in Icc (-1) 1, (gegenbauerThreeHalves ℝ n).eval x * f x ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc (-1) 1)] 0 :=
  ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero _ (span_range_gegenbauerThreeHalves ℝ) hf h

/-- **Completeness of the Gegenbauer polynomials of index `3/2` in `L¹[0, 1]`.** An integrable
function on the unit interval whose integral against every `C_n^{(3/2)}(2u - 1)` vanishes is almost
everywhere zero on `[0, 1]`. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq_zero
    (hf : IntegrableOn f (Icc 0 1) μ)
    (h : ∀ n, ∫ u in Icc 0 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * f u ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc 0 1)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero _
    (span_range_shiftedGegenbauerThreeHalvesSequence ℝ) hf fun n => ?_
  simp only [shiftedGegenbauerThreeHalvesSequence_apply, eval_comp, eval_sub, eval_mul, eval_C,
    eval_X, eval_one]
  exact h n

/-- **The integrals against `C_n^{(3/2)}(2u - 1)` determine an integrable function on `[0, 1]`.**
Two integrable functions on the unit interval with equal integrals against every
`C_n^{(3/2)}(2u - 1)` agree almost everywhere on `[0, 1]`. -/
theorem ae_eq_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq {g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 1) μ) (hg : IntegrableOn g (Icc 0 1) μ)
    (h : ∀ n, ∫ u in Icc 0 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * f u ∂μ =
      ∫ u in Icc 0 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * g u ∂μ) :
    f =ᵐ[μ.restrict (Icc 0 1)] g := by
  refine ae_eq_of_forall_setIntegral_Icc_eval_mul_eq _
    (span_range_shiftedGegenbauerThreeHalvesSequence ℝ) hf hg fun n => ?_
  simp only [shiftedGegenbauerThreeHalvesSequence_apply, eval_comp, eval_sub, eval_mul, eval_C,
    eval_X, eval_one]
  exact h n

end EpsilonEridani
