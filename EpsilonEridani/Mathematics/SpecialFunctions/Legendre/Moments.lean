/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Basic
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy
import Mathlib.Algebra.Polynomial.Sequence

/-!
# The moments of the Legendre polynomials below their degree

The Legendre polynomial `Pₙ` is orthogonal on `[-1, 1]` to every polynomial of degree less than
`n`, because such a polynomial is a combination of `P₀, …, Pₙ₋₁`, the family having exact degrees.
In particular its moments `∫₋₁¹ xᵏ Pₙ (x) dx` vanish for `k < n`.

After the affine change of variable `x = 2u - 1`, which maps the unit interval onto `[-1, 1]`,
the same holds for the shifted polynomials `Pₙ (2u - 1)` and the moments `∫₀¹ uᵏ Pₙ (2u - 1) du`,
`k < n`. Adding a multiple of `Pₙ (2u - 1)` to a function on the unit interval therefore leaves
its moments of order `0, …, n - 1` unchanged: this is the explicit form of the statement that no
finite set of moments determines a function on a compact interval
(`EpsilonEridani.exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero`).

## Main statements

* `EpsilonEridani.Polynomial.integral_legendre_mul_eval_of_degree_lt`: `Pₙ` is orthogonal on
  `[-1, 1]` to every polynomial of degree less than `n`;
* `EpsilonEridani.Polynomial.integral_pow_mul_legendre_of_lt`: `∫₋₁¹ xᵏ Pₙ (x) dx = 0` for
  `k < n`;
* `EpsilonEridani.Polynomial.integral_pow_mul_legendre_two_mul_sub_one_of_lt`:
  `∫₀¹ uᵏ Pₙ (2u - 1) du = 0` for `k < n`.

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
  let S : Sequence ℝ := ⟨legendre, degree_legendre⟩
  have hmem : q ∈ Submodule.span ℝ (S '' Iio n) := by
    rw [S.span_degreeLT fun i _ => (leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit]
    exact mem_degreeLT.2 hq
  rw [intervalIntegral.integral_of_le (by norm_num)]
  have h := integral_eval_mul_eq_zero_of_mem_span (μ := volume.restrict (Ioc (-1) 1))
    (f := fun x => (legendre n).eval x)
    (fun p => (by fun_prop : Continuous fun x => p.eval x * (legendre n).eval x).integrableOn_Ioc)
    (by
      rintro _ ⟨i, hi, rfl⟩
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      exact integral_legendre_mul_legendre_of_ne (ne_of_lt hi)) hmem
  simpa only [mul_comm] using h

/-- **The moments of `Pₙ` below its degree vanish**: `∫₋₁¹ xᵏ Pₙ (x) dx = 0` for `k < n`. -/
theorem integral_pow_mul_legendre_of_lt {k n : ℕ} (h : k < n) :
    ∫ x in (-1 : ℝ)..1, x ^ k * (legendre n).eval x = 0 := by
  have h₀ := integral_legendre_mul_eval_of_degree_lt (q := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast h)
  simpa only [eval_pow, eval_X, mul_comm] using h₀

/-- **The moments of the shifted Legendre polynomial below its degree vanish**:
`∫₀¹ uᵏ Pₙ (2u - 1) du = 0` for `k < n`. Under `x = 2u - 1` the monomial `uᵏ` becomes the
polynomial `((x + 1) / 2)ᵏ` of degree `k`, to which `Pₙ` is orthogonal on `[-1, 1]`. -/
theorem integral_pow_mul_legendre_two_mul_sub_one_of_lt {k n : ℕ} (h : k < n) :
    ∫ u in (0 : ℝ)..1, u ^ k * (legendre n).eval (2 * u - 1) = 0 := by
  -- `uᵏ = q (2u - 1)` with `q = (1 / 2)ᵏ (X + 1)ᵏ` of degree `k`
  set q : ℝ[X] := C ((1 / 2 : ℝ) ^ k) * (X + 1) ^ k with hq_def
  have hq : q.degree < n := by
    have hk : q.degree ≤ k := by
      rw [hq_def]
      compute_degree
      exact le_rfl
    exact hk.trans_lt (by exact_mod_cast h)
  have hu : ∀ u : ℝ, u ^ k * (legendre n).eval (2 * u - 1) =
      (legendre n).eval (2 * u - 1) * q.eval (2 * u - 1) := fun u => by
    simp only [hq_def, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, ← mul_pow]
    ring
  have key := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x => (legendre n).eval x * q.eval x) two_ne_zero 1
  rw [intervalIntegral.integral_congr fun u _ => hu u, key]
  norm_num [integral_legendre_mul_eval_of_degree_lt hq]

end Polynomial

end EpsilonEridani
