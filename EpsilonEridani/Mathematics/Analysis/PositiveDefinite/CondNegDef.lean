/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.CondNegDef
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Growth bounds for conditionally negative definite functions

An even conditionally negative definite function `ψ` on an additive commutative group with
`ψ 0 = 0` is nonnegative, and its square root is subadditive,
`√ψ (x + y) ≤ √ψ x + √ψ y`. Consequently `ψ` grows at most quadratically along multiples,
`ψ (n • x) ≤ n² ψ x`. These are the elementary necessary conditions for conditional negative
definiteness: a function that grows faster than quadratically between two multiples of one point,
such as `‖x‖ ^ 4` near the origin, is not conditionally negative definite.

The subadditivity uses only the defining inequality on the three points `0`, `x` and `x + y`: the
resulting quadratic form in the coefficients is negative semidefinite, so its discriminant is
nonpositive.

## Main results

* `apply_zero_le_of_isCondNegDef`: an even conditionally negative definite function is bounded
  below by its value at zero.
* `sqrt_apply_add_le_of_isCondNegDef`: subadditivity of `√ψ`.
* `sqrt_apply_nsmul_le_of_isCondNegDef`, `apply_nsmul_le_of_isCondNegDef`: growth along
  multiples, `√ψ (n • x) ≤ n √ψ x` and `ψ (n • x) ≤ n² ψ x`.

These statements and their proofs follow the semivariogram case of TauCeti,
`TauCeti.IsIntrinsicallyStationary.sqrt_semivariogram_add_le` and
`TauCeti.IsIntrinsicallyStationary.semivariogram_nsmul_le`, there proved from a realisation of the
semivariogram by a random field. Here they are derived from conditional negative definiteness
alone, for functions that are not given as semivariograms.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups*, Graduate Texts in
  Mathematics 100, Springer, 1984, chapter 3.
-/

public section

open TauCeti

namespace EpsilonEridani

variable {G : Type*} [AddCommGroup G] {ψ : G → ℝ}

/-- An even conditionally negative definite function is bounded below by its value at zero. In
particular it is nonnegative when it vanishes at zero. -/
theorem apply_zero_le_of_isCondNegDef (hψ : IsCondNegDef ψ) (heven : Function.Even ψ) (x : G) :
    ψ 0 ≤ ψ x := by
  have h := hψ.sum_nonpos ![1, -1] ![x, 0] (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero,
    zero_sub, heven x] at h
  linarith

/-- **Subadditivity of `√ψ`**: for an even conditionally negative definite function `ψ` with
`ψ 0 = 0`, `√ψ (x + y) ≤ √ψ x + √ψ y`. -/
theorem sqrt_apply_add_le_of_isCondNegDef (hψ : IsCondNegDef ψ) (heven : Function.Even ψ)
    (hzero : ψ 0 = 0) (x y : G) : √(ψ (x + y)) ≤ √(ψ x) + √(ψ y) := by
  have ha : 0 ≤ ψ x := hzero ▸ apply_zero_le_of_isCondNegDef hψ heven x
  have hb : 0 ≤ ψ y := hzero ▸ apply_zero_le_of_isCondNegDef hψ heven y
  -- the defining inequality on the points `0`, `x`, `x + y` with coefficients `s`, `-(s + 1)`, `1`
  have hquad (s : ℝ) : 0 ≤ ψ x * (s * s) + (ψ x + ψ y - ψ (x + y)) * s + ψ y := by
    have h := hψ.sum_nonpos ![s, -(s + 1), 1] ![0, x, x + y] (by simp [Fin.sum_univ_three])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_self, sub_zero, zero_sub, sub_add_cancel_left,
      add_sub_cancel_left, heven x, heven y, heven (x + y), hzero] at h
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc,
    ← Real.sqrt_mul ha]
  have hab := Real.sq_sqrt (mul_nonneg ha hb)
  have := Real.sqrt_nonneg (ψ x * ψ y)
  nlinarith

/-- For an even conditionally negative definite function `ψ` with `ψ 0 = 0`,
`√ψ (n • x) ≤ n √ψ x`. -/
theorem sqrt_apply_nsmul_le_of_isCondNegDef (hψ : IsCondNegDef ψ) (heven : Function.Even ψ)
    (hzero : ψ 0 = 0) (n : ℕ) (x : G) : √(ψ (n • x)) ≤ n * √(ψ x) := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_one_mul]
    exact (sqrt_apply_add_le_of_isCondNegDef hψ heven hzero _ _).trans (by gcongr)

/-- **Quadratic growth along multiples**: for an even conditionally negative definite function
`ψ` with `ψ 0 = 0`, `ψ (n • x) ≤ n² ψ x`. -/
theorem apply_nsmul_le_of_isCondNegDef (hψ : IsCondNegDef ψ) (heven : Function.Even ψ)
    (hzero : ψ 0 = 0) (n : ℕ) (x : G) : ψ (n • x) ≤ (n : ℝ) ^ 2 * ψ x := by
  have key := sqrt_apply_nsmul_le_of_isCondNegDef hψ heven hzero n x
  rwa [Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (hzero ▸ apply_zero_le_of_isCondNegDef hψ heven x)] at key

end EpsilonEridani
