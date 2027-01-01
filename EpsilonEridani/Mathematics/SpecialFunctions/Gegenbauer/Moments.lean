/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.UnitInterval
import EpsilonEridani.Mathematics.Probability.Moments.Determinacy
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The moments of the Gegenbauer polynomials of index `3/2`

The Gegenbauer polynomials `C_n^{(3/2)}` are orthogonal for the weight measure `(1 - x²) dx` on
`(-1, 1]` (`EpsilonEridani.Mathematics.SpecialFunctions.Gegenbauer.Measure`). This file computes
their *moments* against that weight, `∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx`, for every `k` and `n`.
Three statements cover all cases:

* below the degree, `k < n`, the moment vanishes, because `C_n^{(3/2)}` is orthogonal to every
  polynomial of degree less than `n` (`integral_gegenbauerThreeHalves_mul_eval_of_degree_lt`);
* when `n + k` is odd it vanishes by parity, the weight being invariant under `x ↦ -x`
  (`isNegInvariant_gegenbauerThreeHalvesMeasure`);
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
`n ≡ k (mod 2)` (`integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one_of_lt`
and `integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one_of_odd`), with the
weights given by `integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one`.

Without the weight, the integrals of `C_n^{(3/2)}` and of `x C_n^{(3/2)}(x)` over `[-1, 1]` are
`1 + (-1)ⁿ` and `1 - (-1)ⁿ` (`intervalIntegral_gegenbauerThreeHalves`,
`intervalIntegral_mul_gegenbauerThreeHalves`), from the recurrence and the derivative of
`(1 - x²) C_n^{(3/2)}(x)`, which vanishes at both endpoints. On the unit interval they give
`∫₀¹ (1 - u) C_n^{(3/2)}(2u - 1) du = (-1)ⁿ / 2`, from which the inverse moment
`∫₀¹ φ(u) / u du = 6 ∑ₙ aₙ ∫₀¹ (1 - u) C_n^{(3/2)}(2u - 1) du` of an amplitude with finitely many
Gegenbauer terms is read off.

## Main statements

* `EpsilonEridani.integral_pow_gegenbauerThreeHalvesMeasure`: the moments of the weight,
  `∫₋₁¹ xᵏ (1 - x²) dx = 4 / ((k + 1) (k + 3))` for even `k` and `0` for odd `k`.
* `EpsilonEridani.integral_gegenbauerThreeHalves_mul_eval_of_degree_lt`: `C_n^{(3/2)}` is
  orthogonal to every polynomial of degree less than `n`; in particular
  `EpsilonEridani.integral_pow_mul_gegenbauerThreeHalves_of_lt`, the moments below the degree
  vanish.
* `EpsilonEridani.integral_pow_mul_gegenbauerThreeHalves_of_odd`: the moments with `n + k` odd
  vanish, by the reflection invariance of the weight measure
  (`EpsilonEridani.isNegInvariant_gegenbauerThreeHalvesMeasure`).
* `EpsilonEridani.integral_pow_mul_gegenbauerThreeHalves`: the closed form of the moment of order
  `n + 2j`.
* `EpsilonEridani.integral_gegenbauerThreeHalves`:
  `∫₋₁¹ C_n^{(3/2)}(x) (1 - x²) dx = (4 / 3) δ_{n0}`.
* `EpsilonEridani.integral_gegenbauerThreeHalves_two_mul_sub_one`,
  `EpsilonEridani.setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_six_mul_mul_one_sub`
  (the same against `6 u (1 - u) du` on `[0, 1]`, with its variant `…_mul_sum` for the moments of a
  finite Gegenbauer expansion),
  `EpsilonEridani.integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one`, with
  its vanishing cases `…_of_lt` and `…_of_odd`: the same on the unit interval, against
  `u (1 - u) du`, as functions of `2u - 1`.
* `EpsilonEridani.integral_gegenbauerThreeHalves_two_mul_sub_one_mul_eval_of_degree_lt`:
  `C_n^{(3/2)}(2u - 1)` is orthogonal on the unit interval to every polynomial of degree less
  than `n`.
* `EpsilonEridani.intervalIntegral_gegenbauerThreeHalves` and
  `EpsilonEridani.intervalIntegral_mul_gegenbauerThreeHalves`: without the weight,
  `∫₋₁¹ C_n^{(3/2)}(x) dx = 1 + (-1)ⁿ` and `∫₋₁¹ x C_n^{(3/2)}(x) dx = 1 - (-1)ⁿ`; on the unit
  interval, `EpsilonEridani.intervalIntegral_gegenbauerThreeHalves_two_mul_sub_one`,
  `EpsilonEridani.intervalIntegral_mul_gegenbauerThreeHalves_two_mul_sub_one` and
  `EpsilonEridani.intervalIntegral_one_sub_mul_gegenbauerThreeHalves_two_mul_sub_one`.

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

/-! ### The zeroth moment on the unit interval -/

section

local notation "μ" => gegenbauerThreeHalvesUnitIntervalMeasure

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The weighted integral of an `L²` function is its zeroth Gegenbauer coordinate divided
by `√6`. -/
theorem integral_eq_inv_sqrt_six_mul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_zero
    (f : Lp 𝕜 2 μ) :
    ∫ u, f u ∂μ =
      (Real.sqrt 6 : 𝕜)⁻¹ * (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜).repr f 0 := by
  have hsqrt : (Real.sqrt 6 : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (by positivity)
  rw [gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_apply_eq_mul_integral]
  simp only [sqrt_eight_div_sqrt_gegenbauerThreeHalvesNormSq_zero, gegenbauerThreeHalves_zero,
    eval_one, map_one, one_mul, RCLike.algebraMap_eq_ofReal, ← mul_assoc,
    inv_mul_cancel₀ hsqrt]

/-- The normalized shifted Gegenbauer modes of positive degree have zero weighted integral.
The constant mode has weighted integral `1 / √6`. -/
@[simp↓]
theorem integral_gegenbauerThreeHalvesUnitIntervalHilbertBasis (n : ℕ) :
    ∫ u, (gegenbauerThreeHalvesUnitIntervalHilbertBasis 𝕜 n) u ∂μ =
      if n = 0 then (Real.sqrt 6 : 𝕜)⁻¹ else 0 := by
  rw [integral_eq_inv_sqrt_six_mul_gegenbauerThreeHalvesUnitIntervalHilbertBasis_repr_zero,
    HilbertBasis.repr_self]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, lp.single_apply_ne _ _ _ (Ne.symm hn)]

end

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
  have h := integral_eval_mul_eq_zero_of_degree_lt (S := gegenbauerThreeHalvesSequence ℝ)
    (μ := gegenbauerThreeHalvesMeasure)
    (fun p => by
      rw [gegenbauerThreeHalvesSequence_apply]
      exact integrable_eval_mul_eval_gegenbauerThreeHalvesMeasure p (gegenbauerThreeHalves ℝ n))
    (fun i hi => by
      simp only [gegenbauerThreeHalvesSequence_apply]
      exact integral_gegenbauerThreeHalves_mul_gegenbauerThreeHalves_of_ne (ne_of_lt hi)) hq
  rwa [gegenbauerThreeHalvesSequence_apply] at h

/-- The pairing of a polynomial `p` with `Xᵐ` against the weight, written as the moment
`∫₋₁¹ xᵐ p(x) (1 - x²) dx`. -/
private theorem integral_eval_mul_eval_X_pow (p : ℝ[X]) (m : ℕ) :
    ∫ x, p.eval x * (X ^ m).eval x ∂gegenbauerThreeHalvesMeasure =
      ∫ x, x ^ m * p.eval x ∂gegenbauerThreeHalvesMeasure :=
  integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [eval_pow, eval_X, mul_comm])

/-- **The moments of `C_n^{(3/2)}` below its degree vanish**:
`∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx = 0` for `k < n`. -/
theorem integral_pow_mul_gegenbauerThreeHalves_of_lt {k n : ℕ} (h : k < n) :
    ∫ x, x ^ k * (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure = 0 := by
  rw [← integral_eval_mul_eval_X_pow]
  exact integral_gegenbauerThreeHalves_mul_eval_of_degree_lt
    (by rw [degree_X_pow]; exact_mod_cast h)

/-- **The moments of `C_n^{(3/2)}` of the opposite parity vanish**:
`∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx = 0` when `n + k` is odd, since the integrand is then odd and
the weight measure is invariant under `x ↦ -x`. -/
theorem integral_pow_mul_gegenbauerThreeHalves_of_odd {k n : ℕ} (h : Odd (n + k)) :
    ∫ x, x ^ k * (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure = 0 := by
  refine integral_eq_zero_of_odd (Filter.Eventually.of_forall fun x => ?_)
  have h₁ : (-1 : ℝ) ^ n * (-1) ^ k = -1 := by rw [← pow_add]; exact h.neg_one_pow
  rw [gegenbauerThreeHalves_eval_neg, neg_pow]
  linear_combination (x ^ k * (gegenbauerThreeHalves ℝ n).eval x) * h₁

/-! ### The closed form -/

/-- **The moments of the Gegenbauer polynomials of index `3/2`.** For all `n` and `j`,
`∫₋₁¹ x^{n+2j} C_n^{(3/2)}(x) (1 - x²) dx = 2 (n + 1) (n + 2) (n + 2j)! / (2ʲ j! (2n + 2j + 3)‼)`.
Together with `integral_pow_mul_gegenbauerThreeHalves_of_lt` and
`integral_pow_mul_gegenbauerThreeHalves_of_odd` this determines every moment
`∫₋₁¹ xᵏ C_n^{(3/2)}(x) (1 - x²) dx`. -/
theorem integral_pow_mul_gegenbauerThreeHalves : ∀ n j : ℕ,
    ∫ x, x ^ (n + 2 * j) * (gegenbauerThreeHalves ℝ n).eval x ∂gegenbauerThreeHalvesMeasure =
      2 * ((n : ℝ) + 1) * (n + 2) * (n + 2 * j)! / (2 ^ j * j ! * (2 * n + 2 * j + 3)‼)
  | 0, j => by
    -- the moments of the weight, with `(2j + 1)! = (2j + 1)‼ (2j)‼ = (2j + 1)‼ 2ʲ j!`
    have hd := Nat.factorial_eq_mul_doubleFactorial (2 * j)
    rw [Nat.doubleFactorial_two_mul, Nat.factorial_succ] at hd
    replace hd := congrArg (Nat.cast : ℕ → ℝ) hd
    simp only [gegenbauerThreeHalves_zero, eval_one, mul_one, zero_add, Nat.cast_zero, mul_zero,
      integral_pow_gegenbauerThreeHalvesMeasure, even_two_mul, ite_true,
      Nat.doubleFactorial_add_two]
    push_cast at hd ⊢
    field_simp
    linear_combination (-4 * (2 * (j : ℝ) + 3)) * hd
  | 1, j => by
    -- `C_1^{(3/2)} = 3 X`, so this is three times a moment of the weight
    have hm : ∀ x : ℝ, x ^ (1 + 2 * j) * (gegenbauerThreeHalves ℝ 1).eval x =
        3 * x ^ (2 * j + 2) := fun x => by
      simp only [gegenbauerThreeHalves_one, eval_mul, eval_C, eval_X]
      ring
    simp only [hm, integral_const_mul, integral_pow_gegenbauerThreeHalvesMeasure,
      show Even (2 * j + 2) from (even_two_mul j).add even_two, ite_true]
    rw [Nat.add_comm 1 (2 * j), Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul,
      show 2 * 1 + 2 * j + 3 = 2 * j + 1 + 2 + 2 by ring, Nat.doubleFactorial_add_two,
      Nat.doubleFactorial_add_two]
    push_cast
    field_simp
    ring
  | n + 2, j => by
    -- the three-term recurrence against `x^{n+2+2j}`, with the closed forms at `n + 1` and `n`
    have h := integral_gegenbauerThreeHalves_add_two_mul n (X ^ (n + 2 + 2 * j))
    have hX : ∫ x, (X * gegenbauerThreeHalves ℝ (n + 1)).eval x * (X ^ (n + 2 + 2 * j)).eval x
        ∂gegenbauerThreeHalvesMeasure = ∫ x, x ^ (n + 1 + 2 * (j + 1)) *
          (gegenbauerThreeHalves ℝ (n + 1)).eval x ∂gegenbauerThreeHalvesMeasure :=
      integral_congr_ae (ae_of_all _ fun x => by simp only [eval_mul, eval_pow, eval_X]; ring)
    have h₀ := integral_pow_mul_gegenbauerThreeHalves n (j + 1)
    rw [show n + 2 * (j + 1) = n + 2 + 2 * j by ring] at h₀
    rw [hX, integral_eval_mul_eval_X_pow, integral_eval_mul_eval_X_pow, h₀,
      integral_pow_mul_gegenbauerThreeHalves (n + 1) (j + 1)] at h
    -- express every factorial through `(n + 2j + 2)!`, `j!` and `(2n + 2j + 5)‼`
    rw [show n + 1 + 2 * (j + 1) = n + 2 + 2 * j + 1 by ring, Nat.factorial_succ (n + 2 + 2 * j),
      Nat.factorial_succ j, show 2 * (n + 1) + 2 * (j + 1) + 3 = 2 * n + 2 * j + 5 + 2 by ring,
      show 2 * n + 2 * (j + 1) + 3 = 2 * n + 2 * j + 5 by ring, Nat.doubleFactorial_add_two] at h
    rw [show 2 * (n + 2) + 2 * j + 3 = 2 * n + 2 * j + 5 + 2 by ring, Nat.doubleFactorial_add_two]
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

/-- **The integral of `C_n^{(3/2)}(2u - 1)` against `6 u (1 - u)` over the unit interval**:
`∫₀¹ C_n^{(3/2)}(2u - 1) 6 u (1 - u) du = δ_{n0}`, `integral_gegenbauerThreeHalves_two_mul_sub_one`
written as a set integral for Lebesgue measure. -/
@[simp]
theorem setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_six_mul_mul_one_sub (n : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * (6 * u * (1 - u)) =
      if n = 0 then 1 else 0 := by
  have h := setIntegral_Icc_six_mul_mul_one_sub_smul fun u =>
    (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)
  simp only [smul_eq_mul, integral_gegenbauerThreeHalves_two_mul_sub_one] at h
  simp_rw [mul_comm ((gegenbauerThreeHalves ℝ n).eval _), h]
  split_ifs <;> norm_num

/-- **The Gegenbauer moments of a finite expansion** on the unit interval: for a finite set `S`
of degrees, the integral of `C_n^{(3/2)}(2u - 1)` against
`6 u (1 - u) ∑_{k ∈ S} b_k C_k^{(3/2)}(2u - 1)` is three quarters of the squared norm
`∫₋₁¹ C_n^{(3/2)}(x)² (1 - x²) dx` of `C_n^{(3/2)}`, that is
`(3 / 4) * gegenbauerThreeHalvesNormSq n`, times `b_n` for `n ∈ S` and zero otherwise, by the
orthogonality of the `C_k^{(3/2)}(2u - 1)` for the weight `u (1 - u)`. As a simplification rule it
is tried before the subterms are simplified, so that it also applies in the explicit degrees `0`
and `1`, where the Gegenbauer polynomials inside the integrand would otherwise be rewritten
first. -/
@[simp↓]
theorem setIntegral_Icc_gegenbauerThreeHalves_two_mul_sub_one_mul_six_mul_mul_one_sub_mul_sum
    (S : Finset ℕ) (b : ℕ → ℝ) (n : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) 1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * (6 * u * (1 - u) *
        ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) =
      if n ∈ S then (3 / 4) * gegenbauerThreeHalvesNormSq n * b n else 0 := by
  have hint (u : ℝ) : (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * (6 * u * (1 - u) *
      ∑ k ∈ S, b k * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) =
      (6 * u * (1 - u)) • ∑ k ∈ S, b k * ((gegenbauerThreeHalves ℝ n).eval
        (2 * u - 1) * (gegenbauerThreeHalves ℝ k).eval (2 * u - 1)) := by
    simp_rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hint]
  rw [setIntegral_Icc_six_mul_mul_one_sub_smul, smul_eq_mul,
    integral_finsetSum _ fun k _ =>
      (ContinuousOn.integrable_gegenbauerThreeHalvesUnitIntervalMeasure (by fun_prop)).const_mul _]
  simp_rw [integral_const_mul,
    integral_gegenbauerThreeHalves_two_mul_sub_one_mul_gegenbauerThreeHalves_two_mul_sub_one,
    mul_ite, mul_zero, Finset.sum_ite_eq]
  split_ifs
  · field_simp
    ring
  · simp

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
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linear_combination (-1 / 2 : ℝ) * h

/-- **The moments on the unit interval below the degree vanish**: in the variable `ξ = 2u - 1`,
`∫₀¹ ξᵏ C_n^{(3/2)}(ξ) u (1 - u) du = 0` for `k < n`, one eighth of
`integral_pow_mul_gegenbauerThreeHalves_of_lt`. -/
theorem integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one_of_lt {k n : ℕ}
    (h : k < n) :
    ∫ u, (2 * u - 1) ^ k * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)
      ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := by
  have h' :=
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
      fun x => x ^ k * (gegenbauerThreeHalves ℝ n).eval x
  rw [integral_pow_mul_gegenbauerThreeHalves_of_lt h, smul_eq_mul] at h'
  linarith

/-- **The moments on the unit interval of the opposite parity vanish**: in the variable
`ξ = 2u - 1`, `∫₀¹ ξᵏ C_n^{(3/2)}(ξ) u (1 - u) du = 0` when `n + k` is odd, one eighth of
`integral_pow_mul_gegenbauerThreeHalves_of_odd`. -/
theorem integral_two_mul_sub_one_pow_mul_gegenbauerThreeHalves_two_mul_sub_one_of_odd {k n : ℕ}
    (h : Odd (n + k)) :
    ∫ u, (2 * u - 1) ^ k * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)
      ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := by
  have h' :=
    integral_gegenbauerThreeHalvesMeasure_eq_smul_integral_gegenbauerThreeHalvesUnitIntervalMeasure
      fun x => x ^ k * (gegenbauerThreeHalves ℝ n).eval x
  rw [integral_pow_mul_gegenbauerThreeHalves_of_odd h, smul_eq_mul] at h'
  linarith

/-- **`C_n^{(3/2)}(2u - 1)` is orthogonal to every polynomial of degree less than `n`** for the
weight `u (1 - u)` on the unit interval, the shifted family `C_m^{(3/2)}(2u - 1)` having exact
degrees. -/
theorem integral_gegenbauerThreeHalves_two_mul_sub_one_mul_eval_of_degree_lt {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < n) :
    ∫ u, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) * q.eval u
      ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := by
  have h := integral_eval_mul_eq_zero_of_degree_lt (S := shiftedGegenbauerThreeHalvesSequence ℝ)
    (μ := gegenbauerThreeHalvesUnitIntervalMeasure)
    (fun p => (p.continuous.mul (shiftedGegenbauerThreeHalvesSequence ℝ n).continuous).continuousOn
      |>.integrable_gegenbauerThreeHalvesUnitIntervalMeasure)
    (fun i hi => by simp [hi.ne]) hq
  simpa using h

/-! ### The integrals without the weight -/

/-- The integral of `C_{n+1}^{(3/2)}` over `[-1, 1]` is that of `x C_n^{(3/2)}(x)`: the derivative
of `(1 - x²) C_n^{(3/2)}(x)`, which vanishes at both endpoints, is
`(n + 1) (x C_n^{(3/2)}(x) - C_{n+1}^{(3/2)}(x))`. -/
private theorem intervalIntegral_gegenbauerThreeHalves_succ (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (gegenbauerThreeHalves ℝ (n + 1)).eval x =
      ∫ x in (-1 : ℝ)..1, x * (gegenbauerThreeHalves ℝ n).eval x := by
  have hd : derivative ((1 - X ^ 2) * gegenbauerThreeHalves ℝ n) =
      C ((n : ℝ) + 1) * (X * gegenbauerThreeHalves ℝ n - gegenbauerThreeHalves ℝ (n + 1)) := by
    have h := one_sub_X_sq_mul_derivative_gegenbauerThreeHalves ℝ n
    rw [derivative_mul, h]
    simp only [derivative_sub, derivative_one, derivative_X_pow, C_add, C_1, C_eq_natCast,
      C_ofNat, Nat.cast_ofNat]
    ring
  have hFTC := intervalIntegral.integral_deriv_eq_sub' (a := (-1 : ℝ)) (b := 1)
    (fun x => ((1 - X ^ 2) * gegenbauerThreeHalves ℝ n).eval x)
    (_root_.funext fun x => Polynomial.deriv _) (fun x _ => Polynomial.differentiableAt _)
    (Polynomial.continuous _).continuousOn
  -- `1 - x²` vanishes at both endpoints, so the integral of the derivative is `0`
  simp only [hd, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, one_pow, neg_one_sq,
    sub_self, zero_mul, intervalIntegral.integral_const_mul] at hFTC
  have h := (mul_eq_zero.1 hFTC).resolve_left (by positivity)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  linarith

/-- **The integral of `C_n^{(3/2)}` over `[-1, 1]`** is `1 + (-1)ⁿ`: it is `2` for even `n` and
vanishes for odd `n`. -/
@[simp]
theorem intervalIntegral_gegenbauerThreeHalves :
    ∀ n : ℕ, ∫ x in (-1 : ℝ)..1, (gegenbauerThreeHalves ℝ n).eval x = 1 + (-1) ^ n
  | 0 => by norm_num
  | 1 => by
    simp only [gegenbauerThreeHalves_one, eval_mul, eval_C, eval_X]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  | n + 2 => by
    -- the recurrence `(n + 2) C_{n+2} = (2n + 5) X C_{n+1} - (n + 3) C_n` integrates to
    -- `(n + 3) ∫ C_{n+2} = (n + 3) ∫ C_n`, since `∫ X C_{n+1} = ∫ C_{n+2}`
    have h := congrArg (fun p : ℝ[X] => ∫ x in (-1 : ℝ)..1, p.eval x)
      (C_mul_gegenbauerThreeHalves_add_two ℝ n)
    simp only [eval_mul, eval_sub, eval_C, eval_X] at h
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
    simp_rw [mul_assoc] at h
    simp only [intervalIntegral.integral_const_mul] at h
    rw [← intervalIntegral_gegenbauerThreeHalves_succ,
      intervalIntegral_gegenbauerThreeHalves n] at h
    have hn : (n : ℝ) + 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [pow_add, neg_one_sq, mul_one]
    linarith

/-- **The integral of `x C_n^{(3/2)}(x)` over `[-1, 1]`** is `1 - (-1)ⁿ`: it vanishes for even `n`
and is `2` for odd `n`. -/
@[simp]
theorem intervalIntegral_mul_gegenbauerThreeHalves (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, x * (gegenbauerThreeHalves ℝ n).eval x = 1 - (-1) ^ n := by
  rw [← intervalIntegral_gegenbauerThreeHalves_succ, intervalIntegral_gegenbauerThreeHalves,
    pow_succ]
  ring

/-- **The integral of `C_n^{(3/2)}(2u - 1)` over the unit interval** is `(1 + (-1)ⁿ) / 2`. -/
@[simp]
theorem intervalIntegral_gegenbauerThreeHalves_two_mul_sub_one (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) = (1 + (-1) ^ n) / 2 := by
  rw [intervalIntegral.integral_comp_mul_sub (fun x => (gegenbauerThreeHalves ℝ n).eval x)
    two_ne_zero]
  norm_num [intervalIntegral_gegenbauerThreeHalves]
  ring

/-- **The integral of `u C_n^{(3/2)}(2u - 1)` over the unit interval** is `1 / 2` for every `n`. -/
@[simp]
theorem intervalIntegral_mul_gegenbauerThreeHalves_two_mul_sub_one (n : ℕ) :
    ∫ u in (0 : ℝ)..1, u * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) = 1 / 2 := by
  have h : ∀ u : ℝ, u * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) =
      (fun x => (1 + x) / 2 * (gegenbauerThreeHalves ℝ n).eval x) (2 * u - 1) := fun u => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_sub (fun x => (1 + x) / 2 *
    (gegenbauerThreeHalves ℝ n).eval x) two_ne_zero]
  have h' : ∀ x : ℝ, (1 + x) / 2 * (gegenbauerThreeHalves ℝ n).eval x =
      (1 / 2) * (gegenbauerThreeHalves ℝ n).eval x +
        (1 / 2) * (x * (gegenbauerThreeHalves ℝ n).eval x) := fun x => by ring
  simp_rw [h']
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num [intervalIntegral_gegenbauerThreeHalves, intervalIntegral_mul_gegenbauerThreeHalves]
  ring

/-- **The integral of `(1 - u) C_n^{(3/2)}(2u - 1)` over the unit interval** is `(-1)ⁿ / 2`. -/
@[simp]
theorem intervalIntegral_one_sub_mul_gegenbauerThreeHalves_two_mul_sub_one (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u) * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) = (-1) ^ n / 2 := by
  simp_rw [sub_mul, one_mul]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral_gegenbauerThreeHalves_two_mul_sub_one,
    intervalIntegral_mul_gegenbauerThreeHalves_two_mul_sub_one]
  ring

end EpsilonEridani
