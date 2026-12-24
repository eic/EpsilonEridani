/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy

/-!
# The moments of the Legendre polynomials below their degree

The Legendre polynomial `Pₙ` is orthogonal on `[-1, 1]` to every polynomial of degree less than
`n`, because such a polynomial is a combination of `P₀, …, Pₙ₋₁`, the family having exact degrees.
In particular its moments `∫₋₁¹ xᵏ Pₙ (x) dx` vanish for `k < n`.

After the affine change of variable `x = 2u - 1`, which maps the unit interval onto `[-1, 1]`,
the same holds for the shifted polynomials `Pₙ (2u - 1)` on `[0, 1]`, and in particular for the
moments `∫₀¹ uᵏ Pₙ (2u - 1) du`, `k < n`. Adding a multiple of `Pₙ (2u - 1)` to a function on the
unit interval therefore leaves its moments of order `0, …, n - 1` unchanged: this is the explicit
form of the statement that no finite set of moments determines a function on a compact interval
(`EpsilonEridani.exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero`).

## Main statements

* `EpsilonEridani.Polynomial.integral_legendre_mul_eval_of_degree_lt`: `Pₙ` is orthogonal on
  `[-1, 1]` to every polynomial of degree less than `n`;
* `EpsilonEridani.Polynomial.integral_pow_mul_legendre_of_lt`: `∫₋₁¹ xᵏ Pₙ (x) dx = 0` for
  `k < n`;
* `EpsilonEridani.Polynomial.integral_legendre_two_mul_sub_one_mul_eval_of_degree_lt`:
  `Pₙ (2u - 1)` is orthogonal on `[0, 1]` to every polynomial of degree less than `n`;
* `EpsilonEridani.Polynomial.integral_pow_mul_legendre_two_mul_sub_one_of_lt`:
  `∫₀¹ uᵏ Pₙ (2u - 1) du = 0` for `k < n`;
* `EpsilonEridani.Polynomial.setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt`: the moments of
  Mathlib's `shiftedLegendre n`, corresponding to `Pₙ (1 - 2u)`, vanish on `(0, 1]` for `k < n`;
* `EpsilonEridani.Polynomial.not_eval_legendre_two_mul_sub_one_ae_eq_zero`: `Pₙ (2x - 1)` is not
  almost everywhere zero on a nondegenerate interval, so adding a nonzero multiple of it changes a
  function on a set of positive measure.

## References

* [G. Szegő, *Orthogonal Polynomials*, §4.7]
* [NIST Digital Library of Mathematical Functions, §18.2(i)](https://dlmf.nist.gov/18.2)
-/

public section

namespace EpsilonEridani

namespace Polynomial

open _root_.Polynomial MeasureTheory Set

/-- **`Pₙ` is orthogonal on `[-1, 1]` to every polynomial of degree less than `n`**: such a
polynomial is a combination of `P₀, …, Pₙ₋₁`, the family having exact degrees. -/
theorem integral_legendre_mul_eval_of_degree_lt {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * q.eval x = 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  refine integral_eval_mul_eq_zero_of_degree_lt (S := legendreSequence)
    (fun p => (by fun_prop : Continuous fun x => p.eval x * (legendre n).eval x).integrableOn_Ioc)
    (fun i hi => ?_) hq
  simp only [legendreSequence_apply]
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  exact integral_legendre_mul_legendre_of_ne (ne_of_lt hi)

/-- **The moments of `Pₙ` below its degree vanish**: `∫₋₁¹ xᵏ Pₙ (x) dx = 0` for `k < n`. -/
theorem integral_pow_mul_legendre_of_lt {k n : ℕ} (h : k < n) :
    ∫ x in (-1 : ℝ)..1, x ^ k * (legendre n).eval x = 0 := by
  have h₀ := integral_legendre_mul_eval_of_degree_lt (q := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast h)
  simpa only [eval_pow, eval_X, mul_comm] using h₀

/-- **The shifted Legendre polynomial `Pₙ (2u - 1)` is orthogonal on `[0, 1]` to every
polynomial of degree less than `n`**: under `x = 2u - 1` a polynomial `q (u)` becomes
`q ((x + 1) / 2)`, of degree at most that of `q`, to which `Pₙ` is orthogonal on `[-1, 1]`. -/
theorem integral_legendre_two_mul_sub_one_mul_eval_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < n) :
    ∫ u in (0 : ℝ)..1, (legendre n).eval (2 * u - 1) * q.eval u = 0 := by
  -- `q (u) = r (2u - 1)` with `r = q ∘ ((X + 1) / 2)`, of the same degree as `q`
  obtain ⟨r, hr⟩ : ∃ r : ℝ[X], r = q.comp (C (1 / 2 : ℝ) * (X + 1)) := ⟨_, rfl⟩
  have hlin : (C (1 / 2 : ℝ) * (X + 1)).degree = 1 := by
    rw [mul_add, mul_one, degree_linear (by norm_num)]
  have hrdeg : r.degree < n := by
    rwa [hr, degree_comp (by rw [hlin]; exact zero_lt_one), hlin, mul_one]
  have hu : ∀ u : ℝ, (legendre n).eval (2 * u - 1) * q.eval u =
      (legendre n).eval (2 * u - 1) * r.eval (2 * u - 1) := fun u => by
    simp only [hr, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one]
    ring_nf
  have key := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x => (legendre n).eval x * r.eval x) two_ne_zero 1
  rw [intervalIntegral.integral_congr fun u _ => hu u, key]
  norm_num [integral_legendre_mul_eval_of_degree_lt hrdeg]

/-- **The moments of the shifted Legendre polynomial below its degree vanish**:
`∫₀¹ uᵏ Pₙ (2u - 1) du = 0` for `k < n`. -/
theorem integral_pow_mul_legendre_two_mul_sub_one_of_lt {k n : ℕ} (h : k < n) :
    ∫ u in (0 : ℝ)..1, u ^ k * (legendre n).eval (2 * u - 1) = 0 := by
  have h₀ := integral_legendre_two_mul_sub_one_mul_eval_of_degree_lt (q := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast h)
  simpa only [eval_pow, eval_X, mul_comm] using h₀

/-- The moments of Mathlib's shifted Legendre polynomial of degree `n` vanish below degree `n`
on `(0, 1]`. -/
theorem setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt {k n : ℕ} (h : k < n) :
    ∫ x in Ioc (0 : ℝ) 1, x ^ k * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x = 0 := by
  simpa only [eval_pow, eval_X] using
    setIntegral_Ioc_eval_mul_shiftedLegendre_eq_zero (q := X ^ k)
      (by rw [degree_X_pow]; exact_mod_cast h)

/-- **The shifted Legendre polynomial is not almost everywhere zero** on any nondegenerate
interval `[a, b]`: `Pₙ (2x - 1)` is a nonzero polynomial in `x`, taking the value `1` at `x = 1`. -/
theorem not_eval_legendre_two_mul_sub_one_ae_eq_zero (n : ℕ) {a b : ℝ} (hab : a < b) :
    ¬ (fun x => (legendre n).eval (2 * x - 1)) =ᵐ[volume.restrict (Icc a b)] 0 := by
  have heval : ∀ x, ((legendre n).comp (2 * X - 1)).eval x = (legendre n).eval (2 * x - 1) :=
    fun x => by simp
  have hne : (legendre n).comp (2 * X - 1) ≠ 0 := fun h0 => by
    have h1 := heval 1
    norm_num [h0] at h1
  have h := not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero hab hne
  rwa [funext heval] at h

end Polynomial

end EpsilonEridani
