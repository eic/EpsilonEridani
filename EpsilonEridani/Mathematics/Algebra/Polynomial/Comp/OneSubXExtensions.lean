/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Algebra.Polynomial.Comp.OneSubX

/-!
# The coefficients of a polynomial after the substitution `X ↦ 1 - X`

The coefficients of `(1 - X)ʲ` are the signed binomial coefficients, `(-1)ᵐ (j choose m)`, so the
`m`-th coefficient of `p(1 - X)` is `(-1)ᵐ ∑ⱼ (j choose m) pⱼ`. Its top two coefficients are then
`(-1)ᴺ p_N` and `(-1)ᴺ⁻¹ (p_{N-1} + N p_N)` for a polynomial of degree at most `N`. These are what a
computation with an operator that commutes with the reflection `u ↦ 1 - u` of the unit interval
needs, to compare the leading coefficients of `p` and of its reflection.

## Main statements

* `Polynomial.coeff_one_sub_X_pow`: `((1 - X)ʲ).coeff m = (-1)ᵐ (j choose m)`.
* `Polynomial.coeff_comp_one_sub_X_of_natDegree_le`: the coefficients of `p(1 - X)`.
* `Polynomial.coeff_comp_one_sub_X_self_of_natDegree_le`,
  `Polynomial.coeff_comp_one_sub_X_of_natDegree_le_succ`: its top two coefficients.
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- The coefficients of `(1 - X)ʲ` are the signed binomial coefficients. -/
theorem coeff_one_sub_X_pow (j m : ℕ) :
    ((1 - X : R[X]) ^ j).coeff m = (-1) ^ m * j.choose m := by
  have h : (1 - X : R[X]) ^ j = C ((-1) ^ j) * (X + C (-1)) ^ j := by
    rw [C_pow, map_neg, map_one, ← neg_pow, neg_add, neg_neg, neg_add_eq_sub]
  rw [h, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt m j with hmj | hmj
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmj
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_assoc ((-1 : R) ^ k), ← pow_add,
      Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  · simp [Nat.choose_eq_zero_of_lt hmj]

/-- The coefficients of `p(1 - X)`, for a polynomial `p` of degree at most `N`:
`(p(1 - X)).coeff m = (-1)ᵐ ∑_{j ≤ N} (j choose m) pⱼ`. -/
theorem coeff_comp_one_sub_X_of_natDegree_le {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) (m : ℕ) :
    (p.comp (1 - X)).coeff m =
      (-1) ^ m * ∑ j ∈ Finset.range (N + 1), (j.choose m : R) * p.coeff j := by
  conv_lhs => rw [p.as_sum_range' (N + 1) (Nat.lt_succ_of_le hp)]
  rw [sum_comp, finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_comp, coeff_C_mul, coeff_one_sub_X_pow, ← mul_assoc,
    ← ((Commute.neg_one_left (p.coeff j)).pow_left m).eq, mul_assoc, Nat.cast_comm]

/-- The `N`-th coefficient of `p(1 - X)`, for a polynomial `p` of degree at most `N`, is
`(-1)ᴺ p_N`. -/
theorem coeff_comp_one_sub_X_self_of_natDegree_le {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    (p.comp (1 - X)).coeff N = (-1) ^ N * p.coeff N := by
  rw [coeff_comp_one_sub_X_of_natDegree_le hp, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj), Nat.cast_zero, zero_mul]]
  simp

/-- The `M`-th coefficient of `p(1 - X)`, for a polynomial `p` of degree at most `M + 1`, is
`(-1)ᴹ (p_M + (M + 1) p_{M+1})`. -/
theorem coeff_comp_one_sub_X_of_natDegree_le_succ {p : R[X]} {M : ℕ} (hp : p.natDegree ≤ M + 1) :
    (p.comp (1 - X)).coeff M = (-1) ^ M * (p.coeff M + (M + 1) * p.coeff (M + 1)) := by
  rw [coeff_comp_one_sub_X_of_natDegree_le hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj), Nat.cast_zero, zero_mul]]
  simp [Nat.choose_succ_self_right]

end Polynomial
