/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Basic
public import EpsilonEridani.Mathematics.Probability.Moments.Determinacy
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Gegenbauer coefficients determine an integrable function

An integrable function on `[-1, 1]` whose integral against every Gegenbauer polynomial
`C_n^{(3/2)}` vanishes is almost everywhere zero, and likewise on the unit interval `[0, 1]` for
the polynomials `C_n^{(3/2)}(2u - 1)` of the light-cone fraction `u`. No weight and no square
integrability enter: the integrals `∫ C_n^{(3/2)}(x) f(x) dx` are finite for every integrable `f`
on the compact interval, and the polynomials `C_n^{(3/2)}` have exact degree `n`, so they span every
polynomial and the statement reduces to the determinacy of the Hausdorff moment problem,
`EpsilonEridani.ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero`.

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
-/

public section

namespace EpsilonEridani

open MeasureTheory Polynomial Set

variable {f : ℝ → ℝ} {μ : Measure ℝ}

/-- If `∫_s C_n^{(3/2)}(g u) f(u) dμ` vanishes for every `n`, then `∫_s q(g u) f(u) dμ` vanishes for
every real polynomial `q`, the Gegenbauer polynomials spanning all polynomials. -/
private theorem setIntegral_eval_comp_mul_eq_zero {s : Set ℝ} {g : ℝ → ℝ}
    (hint : ∀ q : ℝ[X], IntegrableOn (fun u => q.eval (g u) * f u) s μ)
    (h : ∀ n, ∫ u in s, (gegenbauerThreeHalves ℝ n).eval (g u) * f u ∂μ = 0) (q : ℝ[X]) :
    ∫ u in s, q.eval (g u) * f u ∂μ = 0 := by
  let S : Polynomial.Sequence ℝ := ⟨gegenbauerThreeHalves ℝ, degree_gegenbauerThreeHalves ℝ⟩
  have hmem : q ∈ Submodule.span ℝ (Set.range S) := by
    rw [S.span fun i => (leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit]
    trivial
  induction hmem using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, rfl⟩ := hp
    exact h n
  | zero => simp
  | add p r _ _ hp hr =>
    simp only [eval_add, add_mul]
    rw [integral_add (hint p) (hint r), hp, hr, add_zero]
  | smul c p _ hp =>
    simp only [eval_smul, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hp, mul_zero]

/-- **Completeness of the Gegenbauer polynomials of index `3/2` in `L¹[-1, 1]`.** An integrable
function on `[-1, 1]` whose integral against every `C_n^{(3/2)}` vanishes is almost everywhere
zero on `[-1, 1]`. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_mul_eq_zero
    (hf : IntegrableOn f (Icc (-1) 1) μ)
    (h : ∀ n, ∫ x in Icc (-1) 1, (gegenbauerThreeHalves ℝ n).eval x * f x ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc (-1) 1)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero hf fun k => ?_
  have hint : ∀ q : ℝ[X], IntegrableOn (fun x => q.eval x * f x) (Icc (-1) 1) μ := fun q =>
    hf.continuousOn_mul q.continuous.continuousOn isCompact_Icc
  simpa using setIntegral_eval_comp_mul_eq_zero (g := id) hint h (X ^ k)

/-- **Completeness of the Gegenbauer polynomials of index `3/2` in `L¹[0, 1]`.** An integrable
function on the unit interval whose integral against every `C_n^{(3/2)}(2u - 1)` vanishes is almost
everywhere zero on `[0, 1]`. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_eq_zero
    (hf : IntegrableOn f (Icc 0 1) μ)
    (h : ∀ n, ∫ u in Icc 0 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * f u ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc 0 1)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero hf fun k => ?_
  have hint : ∀ q : ℝ[X], IntegrableOn (fun u => q.eval (2 * u - 1) * f u) (Icc 0 1) μ :=
    fun q => hf.continuousOn_mul (by fun_prop) isCompact_Icc
  -- `u ^ k` is the polynomial `((x + 1) / 2) ^ k` evaluated at `x = 2u - 1`
  have hq := setIntegral_eval_comp_mul_eq_zero hint h ((C (1 / 2) * (X + 1)) ^ k)
  convert hq using 3 with u
  simp only [eval_pow, eval_mul, eval_C, eval_add, eval_X, eval_one]
  ring

end EpsilonEridani
