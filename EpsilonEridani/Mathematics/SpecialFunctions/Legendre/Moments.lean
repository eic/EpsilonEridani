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

On the unit interval the moments of Mathlib's shifted Legendre polynomial `Pₙ(1 - 2u)` also
vanish below degree `n`. The polynomial `Pₙ(2u - 1)` differs from it by the sign `(-1)^n`
(`EpsilonEridani.Polynomial.legendre_comp_two_mul_X_sub_one`).
Adding a multiple of either polynomial leaves the first `n` moments unchanged, illustrating why
no finite set of moments determines a function on a compact interval
(`EpsilonEridani.exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero`).

## Main statements

* `EpsilonEridani.Polynomial.integral_legendre_mul_eval_of_degree_lt`: `Pₙ` is orthogonal on
  `[-1, 1]` to every polynomial of degree less than `n`;
* `EpsilonEridani.Polynomial.setIntegral_Ioc_eval_mul_shiftedLegendre_of_degree_lt`: the
  corresponding lower-degree orthogonality for `Pₙ*` on `(0, 1]`;
* `EpsilonEridani.Polynomial.integral_pow_mul_legendre_of_lt`: `∫₋₁¹ xᵏ Pₙ (x) dx = 0` for
  `k < n`;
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

/-- The shifted Legendre polynomial of degree `n` is orthogonal on `(0, 1]` to every real
polynomial of degree less than `n`. -/
theorem setIntegral_Ioc_eval_mul_shiftedLegendre_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < n) :
    ∫ x in Ioc (0 : ℝ) 1, q.eval x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      0 := by
  let affine : ℝ[X] := C (-1 / 2) * X + C (1 / 2)
  have haffine : affine.degree = 1 := degree_linear (by norm_num)
  have hcomp : (q.comp affine).degree < n := by
    rwa [degree_comp (by rw [haffine]; exact zero_lt_one), haffine, mul_one]
  have heval (t : ℝ) : (q.comp affine).eval t = q.eval ((1 - t) / 2) := by
    simp only [affine, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  rw [setIntegral_Ioc_mul_shiftedLegendre_eq_half_integral]
  calc
    _ = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, (legendre n).eval t * (q.comp affine).eval t := by
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [heval, mul_comm]
    _ = 0 := by rw [integral_legendre_mul_eval_of_degree_lt hcomp, mul_zero]

/-- **The moments of `Pₙ` below its degree vanish**: `∫₋₁¹ xᵏ Pₙ (x) dx = 0` for `k < n`. -/
theorem integral_pow_mul_legendre_of_lt {k n : ℕ} (h : k < n) :
    ∫ x in (-1 : ℝ)..1, x ^ k * (legendre n).eval x = 0 := by
  have h₀ := integral_legendre_mul_eval_of_degree_lt (q := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast h)
  simpa only [eval_pow, eval_X, mul_comm] using h₀

/-- The moments of Mathlib's shifted Legendre polynomial of degree `n` vanish below degree `n`
on `(0, 1]`. -/
theorem setIntegral_Ioc_pow_mul_shiftedLegendre_of_lt {k n : ℕ} (h : k < n) :
    ∫ x in Ioc (0 : ℝ) 1, x ^ k * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x = 0 := by
  simpa only [eval_pow, eval_X] using
    setIntegral_Ioc_eval_mul_shiftedLegendre_of_degree_lt (q := X ^ k)
      (by rw [degree_X_pow]; exact_mod_cast h)

/-- The polynomial `Pₙ(2x - 1)` is orthogonal on `(0, 1]` to every real polynomial of
degree less than `n`. -/
theorem setIntegral_Ioc_eval_mul_legendre_two_mul_sub_one_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < n) :
    ∫ x in Ioc (0 : ℝ) 1, q.eval x * (legendre n).eval (2 * x - 1) = 0 := by
  simp_rw [legendre_eval_two_mul_sub_one_eq_neg_one_pow_mul_shiftedLegendre,
    mul_left_comm (q.eval _) ((-1 : ℝ) ^ n)]
  rw [integral_const_mul, setIntegral_Ioc_eval_mul_shiftedLegendre_of_degree_lt hq, mul_zero]

/-- The moments of `Pₙ(2x - 1)` on `(0, 1]` vanish below degree `n`. This is the real-integral
form of `QFT.Lattice.Moments.mellinDis_legendre_two_mul_sub_one_of_lt`. -/
theorem setIntegral_Ioc_pow_mul_legendre_two_mul_sub_one_of_lt {k n : ℕ} (h : k < n) :
    ∫ x in Ioc (0 : ℝ) 1, x ^ k * (legendre n).eval (2 * x - 1) = 0 := by
  simpa only [eval_pow, eval_X] using
    setIntegral_Ioc_eval_mul_legendre_two_mul_sub_one_of_degree_lt (q := X ^ k)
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
