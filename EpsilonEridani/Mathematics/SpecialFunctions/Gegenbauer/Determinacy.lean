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
polynomial and the statement is the determinacy from the integrals against a polynomial sequence,
`EpsilonEridani.ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero`, at
`EpsilonEridani.gegenbauerThreeHalvesSequence` and at its composite with `2u - 1`.

This is the form of completeness used for a light-cone distribution amplitude, which is integrable
but in general not square integrable against the weight `1 / (u (1 - u))` that the Hilbert-basis
statement of `EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.UnitInterval` would need for
the quotient of the amplitude by `6 u (1 - u)`.

## Main statements

* `EpsilonEridani.ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_mul_eq_zero`: an
  integrable function on `[-1, 1]` with vanishing integrals against every `C_n^{(3/2)}` is almost
  everywhere zero there.
* `ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq_zero`:
  the same on `[0, 1]` for `C_n^{(3/2)}(2u - 1)`.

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
  ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero (gegenbauerThreeHalvesSequence ℝ) hf
    fun n => by rw [gegenbauerThreeHalvesSequence_apply]; exact h n

/-- **Completeness of the Gegenbauer polynomials of index `3/2` in `L¹[0, 1]`.** An integrable
function on the unit interval whose integral against every `C_n^{(3/2)}(2u - 1)` vanishes is almost
everywhere zero on `[0, 1]`. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq_zero
    (hf : IntegrableOn f (Icc 0 1) μ)
    (h : ∀ n, ∫ u in Icc 0 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * f u ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc 0 1)] 0 := by
  have hdeg : 0 < (C 2 * X - 1 : ℝ[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt] <;> simp
  let S : Polynomial.Sequence ℝ :=
    ⟨fun n => (gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1), fun n => by
      rw [degree_comp hdeg, degree_gegenbauerThreeHalves,
        degree_sub_eq_left_of_degree_lt (by simp)]
      simp⟩
  refine ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero S hf fun n => ?_
  simpa [S] using h n

end EpsilonEridani
