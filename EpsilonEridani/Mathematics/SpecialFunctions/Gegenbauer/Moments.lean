/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.UnitInterval
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The moments of the Gegenbauer polynomials of index `3/2`

The Gegenbauer polynomials `C_n^{(3/2)}` are orthogonal for the weight measure `(1 - x²) dx` on
`(-1, 1]` (`EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Measure`). This file computes
their *moments* against that weight, `∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx`, for every `k` and `n`.
Three statements cover all cases:

* below the degree, `k < n`, the moment vanishes, because `C_n^{(3/2)}` is orthogonal to every
  polynomial of degree less than `n` (`integral_gegenbauerThreeHalves_mul_eval_of_degree_lt`);
* when `n + k` is odd it vanishes by parity, the weight being invariant under `x ↦ -x`;
* at `k = n + 2j` it has the closed form

  `∫₋₁¹ x^{n+2j} C_n^{(3/2)}(x) (1 - x²) dx = 2 (n + 1) (n + 2) (n + 2j)! / (2ʲ j! (2n + 2j + 3)‼)`

  (`integral_pow_mul_gegenbauerThreeHalves`), proved by a two-step induction on `n` from the
  three-term recurrence, starting from the moments `4 / ((k + 1) (k + 3))` of the weight itself.

At `n = 0` the closed form is the moment sequence of the weight; at `j = 0` it equals the squared
norm `2 (n + 1) (n + 2) / (2n + 3)` divided by the leading coefficient `(2n + 1)‼ / n!`, since
`C_n^{(3/2)}` differs from its leading term by a polynomial of lower degree.
In particular only `C_0^{(3/2)} = 1` has a non-zero integral against the weight
(`integral_gegenbauerThreeHalves`).

After the change of variable `x = 2u - 1` of
`EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.UnitInterval` these are the statements
from which the normalisation and the moments of a light-cone distribution amplitude
`φ(u) = 6 u (1 - u) ∑ₙ aₙ C_n^{(3/2)}(2u - 1)` are read off. Since
`∫₀¹ 6 u (1 - u) C_n^{(3/2)}(2u - 1) du = δ_{n0}`
(`integral_gegenbauerThreeHalves_two_mul_sub_one`), each term with `n ≥ 1` integrates to zero, so
that termwise the integral of `φ` is the coefficient `a₀`; likewise the moments
`∫₀¹ (2u - 1)ᵏ φ(u) du` receive contributions only from the terms with `n ≤ k` and
`n ≡ k (mod 2)`, with the weights given by
`integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one`.

## Main statements

* `EpsilonEridani.integral_pow_gegenbauerThreeHalvesMeasure`: the moments of the weight,
  `∫₋₁¹ xᵏ (1 - x²) dx = 4 / ((k + 1) (k + 3))` for even `k` and `0` for odd `k`.
* `EpsilonEridani.integral_gegenbauerThreeHalves_mul_eval_of_degree_lt`: `C_n^{(3/2)}` is
  orthogonal to every polynomial of degree less than `n`; in particular
  `EpsilonEridani.integral_pow_mul_gegenbauerThreeHalves_of_lt`, the moments below the degree
  vanish.
* `EpsilonEridani.integral_pow_mul_gegenbauerThreeHalves_of_odd`: the moments with `n + k` odd
  vanish, by the reflection invariance of the weight measure (an `IsNegInvariant` instance).
* `EpsilonEridani.integral_pow_mul_gegenbauerThreeHalves`: the closed form of the moment of order
  `n + 2j`.
* `EpsilonEridani.integral_gegenbauerThreeHalves`:
  `∫₋₁¹ C_n^{(3/2)}(x) (1 - x²) dx = (4 / 3) δ_{n0}`.
* `EpsilonEridani.integral_gegenbauerThreeHalves_two_mul_sub_one`,
  `EpsilonEridani.integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one`: the
  same on the unit interval, against `u (1 - u) du`, as functions of `2u - 1`.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 4th edition (1975),
  chapter IV, §4.7 (the ultraspherical polynomials, their recurrence and parity).
* NIST Digital Library of Mathematical Functions, §18.5 (the Rodrigues formula, from which the
  closed form also follows by integrating by parts `n` times) and §18.9 (the recurrence).
* V. L. Chernyak and A. R. Zhitnitsky, *Asymptotic behavior of exclusive processes in QCD*,
  Phys. Rep. **112** (1984) 173, §3, for the moments `⟨ξᵏ⟩` of a distribution amplitude in terms
  of its Gegenbauer coefficients.
-/

public section

namespace EpsilonEridani

open MeasureTheory Polynomial
open scoped Nat

/-! ### Reflection invariance of the weight measure -/

/-- The weight measure is invariant under `x ↦ -x`, at the level of integrals. -/
private theorem integral_comp_neg_gegenbauerThreeHalvesMeasure (f : ℝ → ℝ) :
    ∫ x, f (-x) ∂gegenbauerThreeHalvesMeasure = ∫ x, f x ∂gegenbauerThreeHalvesMeasure := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    fun x => (1 - x ^ 2) • f x
  simp only [neg_neg, even_two, Even.neg_pow] at h
  rw [integral_gegenbauerThreeHalvesMeasure, integral_gegenbauerThreeHalvesMeasure, h]

/-- The weight measure `(1 - x²) dx` on `(-1, 1]` is invariant under `x ↦ -x`: the weight is even
and the reflected interval `[-1, 1)` differs from `(-1, 1]` by a null set. -/
instance : gegenbauerThreeHalvesMeasure.IsNegInvariant where
  neg_eq_self := by
    rw [Measure.neg_def]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_comp_neg_gegenbauerThreeHalvesMeasure f

/-! ### The moments of the weight -/

/-- **The moments of the weight**: `∫₋₁¹ xᵏ (1 - x²) dx` is `4 / ((k + 1) (k + 3))` for even `k`
and vanishes for odd `k`. -/
@[simp]
theorem integral_pow_gegenbauerThreeHalvesMeasure (k : ℕ) :
    ∫ x, x ^ k ∂gegenbauerThreeHalvesMeasure =
      if Even k then 4 / (((k : ℝ) + 1) * (k + 3)) else 0 := by
  have h : ∀ x : ℝ, (1 - x ^ 2) • x ^ k = x ^ k - x ^ (k + 2) := fun x => by
    rw [smul_eq_mul]
    ring
  rw [integral_gegenbauerThreeHalvesMeasure]
  simp_rw [h]
  rw [intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable _ _)
    ((continuous_pow (k + 2)).intervalIntegrable _ _), integral_pow, integral_pow]
  have h₃ : (-1 : ℝ) ^ (k + 2 + 1) = (-1) ^ (k + 1) := by
    rw [show k + 2 + 1 = k + 1 + 2 by ring, pow_add]
    norm_num
  rw [h₃, one_pow, one_pow]
  push_cast
  split_ifs with hk
  · rw [hk.add_one.neg_one_pow]
    field_simp
    ring
  · rw [(Nat.not_even_iff_odd.1 hk).add_one.neg_one_pow]
    ring

/-! ### Orthogonality to polynomials of lower degree -/

/-- **`C_n^{(3/2)}` is orthogonal to every polynomial of degree less than `n`** for the weight
`1 - x²`: such a polynomial is a combination of `C_0^{(3/2)}, …, C_{n-1}^{(3/2)}`, the family
having exact degrees. -/
theorem integral_gegenbauerThreeHalves_mul_eval_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < n) :
    ∫ x, (gegenbauerThreeHalves ℝ n).eval x * q.eval x ∂gegenbauerThreeHalvesMeasure = 0 := by
  let S : Polynomial.Sequence ℝ := ⟨gegenbauerThreeHalves ℝ, degree_gegenbauerThreeHalves ℝ⟩
  have hmem : q ∈ Submodule.span ℝ (S '' Set.Iio n) := by
    rw [S.span_degreeLT fun i _ => (leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit]
    exact mem_degreeLT.2 hq
  clear hq
  induction hmem using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, hi, rfl⟩ := hp
    exact integral_gegenbauerThreeHalves_mul_gegenbauerThreeHalves_of_ne (ne_of_gt hi)
  | zero => simp
  | add p r _ _ hp hr =>
    simp only [eval_add, mul_add]
    rw [integral_add (by fun_prop : Continuous fun x => (gegenbauerThreeHalves ℝ n).eval x *
        p.eval x).continuousOn.integrable_gegenbauerThreeHalvesMeasure
      (by fun_prop : Continuous fun x => (gegenbauerThreeHalves ℝ n).eval x *
        r.eval x).continuousOn.integrable_gegenbauerThreeHalvesMeasure, hp, hr, add_zero]
  | smul c p _ hp =>
    simp only [eval_smul, smul_eq_mul, mul_left_comm _ c]
    rw [integral_const_mul, hp, mul_zero]

/-- **The moments of `C_n^{(3/2)}` below its degree vanish**:
`∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx = 0` for `k < n`. -/
theorem integral_pow_mul_gegenbauerThreeHalves_of_lt {k n : ℕ} (h : k < n) :
    ∫ x, x ^ k * (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure = 0 := by
  simpa [mul_comm] using integral_gegenbauerThreeHalves_mul_eval_of_degree_lt (q := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast h)

/-- **The moments of `C_n^{(3/2)}` of the opposite parity vanish**:
`∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx = 0` when `n + k` is odd, since the integrand is then odd and
the weight measure is invariant under `x ↦ -x`. -/
theorem integral_pow_mul_gegenbauerThreeHalves_of_odd {k n : ℕ} (h : Odd (n + k)) :
    ∫ x, x ^ k * (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure = 0 := by
  have hodd : ∀ x : ℝ, (-x) ^ k * (gegenbauerThreeHalves ℝ n).eval (-x) =
      -(x ^ k * (gegenbauerThreeHalves ℝ n).eval x) := fun x => by
    have h₁ : (-1 : ℝ) ^ n * (-1) ^ k = -1 := by rw [← pow_add]; exact h.neg_one_pow
    rw [gegenbauerThreeHalves_eval_neg, neg_pow]
    linear_combination (x ^ k * (gegenbauerThreeHalves ℝ n).eval x) * h₁
  have hneg := integral_neg_eq_self (fun x => x ^ k * (gegenbauerThreeHalves ℝ n).eval x)
    gegenbauerThreeHalvesMeasure
  simp only [hodd, integral_neg] at hneg
  linarith

/-! ### The closed form -/

/-- The three-term recurrence `(n + 2) C_{n+2} = (2n + 5) X C_{n+1} - (n + 3) C_n`, integrated
against `xᵏ`. -/
private theorem integral_pow_mul_gegenbauerThreeHalves_add_two (k n : ℕ) :
    ((n : ℝ) + 2) * ∫ x, x ^ k * (gegenbauerThreeHalves ℝ (n + 2)).eval x
        ∂gegenbauerThreeHalvesMeasure =
      (2 * n + 5) * (∫ x, x ^ (k + 1) * (gegenbauerThreeHalves ℝ (n + 1)).eval x
          ∂gegenbauerThreeHalvesMeasure) -
        (n + 3) * ∫ x, x ^ k * (gegenbauerThreeHalves ℝ n).eval x
          ∂gegenbauerThreeHalvesMeasure := by
  have hrec : ∀ x : ℝ, ((n : ℝ) + 2) * (x ^ k * (gegenbauerThreeHalves ℝ (n + 2)).eval x) =
      (2 * n + 5) * (x ^ (k + 1) * (gegenbauerThreeHalves ℝ (n + 1)).eval x) -
        (n + 3) * (x ^ k * (gegenbauerThreeHalves ℝ n).eval x) := fun x => by
    have := congrArg (eval x) (C_mul_gegenbauerThreeHalves_add_two ℝ n)
    simp only [eval_mul, eval_sub, eval_C, eval_X] at this
    rw [pow_succ]
    linear_combination x ^ k * this
  have hint : ∀ j m : ℕ,
      Integrable (fun x => x ^ j * (gegenbauerThreeHalves ℝ m).eval x)
        gegenbauerThreeHalvesMeasure := fun j m =>
    (by fun_prop : Continuous fun x : ℝ => x ^ j *
      (gegenbauerThreeHalves ℝ m).eval x).continuousOn.integrable_gegenbauerThreeHalvesMeasure
  rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hrec),
    integral_sub ((hint _ _).const_mul _) ((hint _ _).const_mul _), integral_const_mul,
    integral_const_mul]

/-- **The moments of the Gegenbauer polynomials of index `3/2`.** For all `n` and `j`,
`∫₋₁¹ x^{n+2j} C_n^{(3/2)}(x) (1 - x²) dx = 2 (n + 1) (n + 2) (n + 2j)! / (2ʲ j! (2n + 2j + 3)‼)`.
Together with `integral_pow_mul_gegenbauerThreeHalves_of_lt` and
`integral_pow_mul_gegenbauerThreeHalves_of_odd` this determines every moment
`∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx`. -/
theorem integral_pow_mul_gegenbauerThreeHalves : ∀ n j : ℕ,
    ∫ x, x ^ (n + 2 * j) * (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure =
      2 * ((n : ℝ) + 1) * (n + 2) * (n + 2 * j)! / (2 ^ j * j ! * (2 * n + 2 * j + 3)‼)
  | 0, j => by
    -- the moments of the weight, with `(2j + 1)! = (2j + 1)‼ 2ʲ j!`
    have hf : ((2 * j + 1)! : ℝ) = (2 * j + 1) * (2 * j)! := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hd : ((2 * j + 1)! : ℝ) = (2 * j + 1)‼ * (2 ^ j * j !) := by
      rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
      push_cast
      ring
    have h₃ : ((2 * j + 3)‼ : ℝ) = (2 * j + 3) * (2 * j + 1)‼ := by
      rw [Nat.doubleFactorial_add_two]
      push_cast
      ring
    simp only [gegenbauerThreeHalves_zero, eval_one, mul_one, zero_add, Nat.cast_zero, mul_zero,
      integral_pow_gegenbauerThreeHalvesMeasure, even_two_mul, ite_true, h₃]
    have : ((2 * j + 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    push_cast
    field_simp
    linear_combination (-4 : ℝ) * (hf.symm.trans hd)
  | 1, j => by
    -- `C_1^{(3/2)} = 3 X`, so this is three times a moment of the weight
    have hm : ∀ x : ℝ, x ^ (1 + 2 * j) * (gegenbauerThreeHalves ℝ 1).eval x =
        3 * x ^ (2 * j + 2) := fun x => by
      simp only [gegenbauerThreeHalves_one, eval_mul, eval_C, eval_X]
      ring
    have hd : ((1 + 2 * j)! : ℝ) = (2 * j + 1)‼ * (2 ^ j * j !) := by
      rw [add_comm, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
      push_cast
      ring
    have h₅ : ((2 * 1 + 2 * j + 3)‼ : ℝ) = (2 * j + 5) * (2 * j + 3) * (2 * j + 1)‼ := by
      rw [show 2 * 1 + 2 * j + 3 = 2 * j + 1 + 2 + 2 by ring, Nat.doubleFactorial_add_two,
        Nat.doubleFactorial_add_two]
      push_cast
      ring
    simp only [hm, integral_const_mul, integral_pow_gegenbauerThreeHalvesMeasure,
      show Even (2 * j + 2) from (even_two_mul j).add even_two, ite_true, hd, h₅]
    have : ((2 * j + 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    push_cast
    field_simp
    ring
  | n + 2, j => by
    have h := integral_pow_mul_gegenbauerThreeHalves_add_two (n + 2 + 2 * j) n
    have h₁ := integral_pow_mul_gegenbauerThreeHalves (n + 1) (j + 1)
    have h₀ := integral_pow_mul_gegenbauerThreeHalves n (j + 1)
    rw [show n + 1 + 2 * (j + 1) = n + 2 + 2 * j + 1 by ring] at h₁
    rw [show n + 2 * (j + 1) = n + 2 + 2 * j by ring] at h₀
    rw [h₁, h₀] at h
    -- express every factorial through `F = (n + 2j + 2)!` and `D = (2n + 2j + 5)‼`
    have eF₁ : ((n + 2 + 2 * j + 1)! : ℝ) = (n + 2 * j + 3) * (n + 2 + 2 * j)! := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have eD₁ : ((2 * (n + 1 : ℕ) + 2 * (j + 1) + 3)‼ : ℝ) =
        (2 * n + 2 * j + 7) * (2 * n + 2 * (j + 1) + 3)‼ := by
      rw [show 2 * (n + 1) + 2 * (j + 1) + 3 = 2 * n + 2 * (j + 1) + 3 + 2 by ring,
        Nat.doubleFactorial_add_two]
      push_cast
      ring
    have eD₂ : ((2 * (n + 2 : ℕ) + 2 * j + 3)‼ : ℝ) = (2 * n + 2 * (j + 1) + 3 + 2 : ℕ)‼ := by
      rw [show 2 * (n + 2) + 2 * j + 3 = 2 * n + 2 * (j + 1) + 3 + 2 by ring]
    have eD₃ : ((2 * n + 2 * (j + 1) + 3 + 2 : ℕ)‼ : ℝ) =
        (2 * n + 2 * j + 7) * (2 * n + 2 * (j + 1) + 3)‼ := by
      rw [Nat.doubleFactorial_add_two]
      push_cast
      ring
    have eJ : ((j + 1)! : ℝ) = (j + 1) * j ! := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [eF₁, eD₁, eJ] at h
    rw [eD₂, eD₃]
    have hD : ((2 * n + 2 * (j + 1) + 3)‼ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hJ : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [h]
    push_cast
    field_simp
    ring

/-! ### The integral of `C_n^{(3/2)}` -/

/-- **Only `C_0^{(3/2)}` has a non-zero integral against the weight**:
`∫₋₁¹ C_n^{(3/2)}(x) (1 - x²) dx = (4 / 3) δ_{n0}`, the orthogonality of `C_n^{(3/2)}` to
`C_0^{(3/2)} = 1`. -/
@[simp]
theorem integral_gegenbauerThreeHalves (n : ℕ) :
    ∫ x, (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure =
      if n = 0 then 4 / 3 else 0 := by
  have h := integral_gegenbauerThreeHalves_mul_gegenbauerThreeHalves 0 n
  simp only [gegenbauerThreeHalves_zero, eval_one, one_mul] at h
  rw [h]
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num [gegenbauerThreeHalvesNormSq_def]
  · simp [hn, hn.symm]

/-! ### On the unit interval -/

/-- **The integral of `C_n^{(3/2)}(2u - 1)` against the weight on the unit interval**:
`∫₀¹ u (1 - u) C_n^{(3/2)}(2u - 1) du = δ_{n0} / 6`, so that
`∫₀¹ 6 u (1 - u) C_n^{(3/2)}(2u - 1) du = δ_{n0}`. Termwise, the unit integral of
`6 u (1 - u) ∑ₙ aₙ C_n^{(3/2)}(2u - 1)` is therefore the coefficient `a₀`. -/
@[simp]
theorem integral_gegenbauerThreeHalves_two_mul_sub_one (n : ℕ) :
    ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)
      ∂gegenbauerThreeHalvesUnitIntervalMeasure = if n = 0 then 1 / 6 else 0 := by
  have h :=
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
      fun x => (gegenbauerThreeHalves ℝ n).eval x
  rw [integral_gegenbauerThreeHalves, smul_eq_mul] at h
  split_ifs at h ⊢ <;> linarith

/-- **The moments on the unit interval.** In the variable `ξ = 2u - 1`,
`∫₀¹ ξ^{n+2j} C_n^{(3/2)}(ξ) u (1 - u) du = (n + 1) (n + 2) (n + 2j)! / (4 · 2ʲ j! (2n + 2j + 3)‼)`,
one eighth of `integral_pow_mul_gegenbauerThreeHalves`. -/
theorem integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one (n j : ℕ) :
    ∫ u, (2 * u - 1) ^ (n + 2 * j) * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)
      ∂gegenbauerThreeHalvesUnitIntervalMeasure =
        ((n : ℝ) + 1) * (n + 2) * (n + 2 * j)! / (4 * (2 ^ j * j ! * (2 * n + 2 * j + 3)‼)) := by
  have h :=
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
      fun x => x ^ (n + 2 * j) * (gegenbauerThreeHalves ℝ n).eval x
  rw [integral_pow_mul_gegenbauerThreeHalves, smul_eq_mul] at h
  have hD : ((2 * n + 2 * j + 3)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hJ : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linear_combination (-1 / 2 : ℝ) * h

end EpsilonEridani
