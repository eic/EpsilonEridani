/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Division

/-!
# Factoring a monomial from a multivariate polynomial

When a monomial with coefficient one divides a polynomial, the constant term of the quotient
is the coefficient at the factored exponent. This gives a factorization with a remainder of
zero constant term.
-/

public section

namespace MvPolynomial

/-- Factoring `monomial m 1` from a polynomial it divides leaves `p.coeff m` as the constant
term of the quotient and a remainder with zero constant term. -/
theorem exists_eq_monomial_mul_C_coeff_add {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) {m : σ →₀ ℕ} (h : monomial m 1 ∣ p) :
    ∃ P : MvPolynomial σ R, constantCoeff P = 0 ∧ p = monomial m 1 * (C (p.coeff m) + P) := by
  obtain ⟨q, rfl⟩ := h
  have hcoeff : (monomial m 1 * q).coeff m = q.coeff 0 := by
    simpa only [add_zero, one_mul] using coeff_monomial_mul 0 m (1 : R) q
  have hsplit : C (q.coeff 0) + q.erase 0 = q := by
    simpa only [single_eq_monomial, monomial_zero'] using AddMonoidAlgebra.single_add_erase 0 q
  refine ⟨q.erase 0, ?_, ?_⟩
  · simp only [constantCoeff_eq, AddMonoidAlgebra.coeff_erase, Finsupp.erase_same]
  · rw [hcoeff, hsplit]

end MvPolynomial
