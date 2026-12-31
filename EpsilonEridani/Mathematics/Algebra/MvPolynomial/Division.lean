/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Division

/-!
# Factoring a common monomial from a sum

A finite sum of monomials with a common lower bound on their exponents factors by that monomial.
The constant term after factoring is the sum of coefficients at the lower bound.
-/

public section

namespace EpsilonEridani.MvPolynomial

open _root_.MvPolynomial

open scoped Classical in
/-- Factoring a common monomial from a finite sum of monomials leaves a constant term
given by the coefficients at the factored exponent and a remainder with zero constant term. -/
theorem exists_sum_monomial_eq_monomial_mul {κ σ R : Type*} [CommSemiring R]
    (s : Finset κ) (d : κ → σ →₀ ℕ) (c : κ → R) (m : σ →₀ ℕ)
    (hm : ∀ i ∈ s, m ≤ d i) :
    ∃ P : MvPolynomial σ R, constantCoeff P = 0 ∧
      ∑ i ∈ s, monomial (d i) (c i) =
        monomial m 1 * (C (∑ i ∈ s with d i = m, c i) + P) := by
  let p : MvPolynomial σ R := ∑ i ∈ s, monomial (d i) (c i)
  let q := p.divMonomial m
  have hdiv : monomial m 1 ∣ p :=
    Finset.dvd_sum fun i hi => monomial_dvd_monomial.mpr ⟨Or.inr (hm i hi), one_dvd _⟩
  have hquot : monomial m 1 * q = p := by
    simpa only [monomial_one_dvd_iff_modMonomial_eq_zero.mp hdiv, add_zero] using
      divMonomial_add_modMonomial p m
  have hcoeff : q.coeff 0 = ∑ i ∈ s with d i = m, c i := by
    simp only [q, p, coeff_divMonomial, add_zero, coeff_sum, coeff_monomial,
      Finset.sum_filter, eq_comm (a := m)]
  have hsplit : C (q.coeff 0) + q.erase 0 = q := by
    rw [← monomial_zero']
    exact AddMonoidAlgebra.single_add_erase 0 q
  refine ⟨q.erase 0, ?_, ?_⟩
  · rw [constantCoeff_eq]
    change (AddMonoidAlgebra.erase 0 q).coeff 0 = 0
    rw [AddMonoidAlgebra.coeff_erase, Finsupp.erase_same]
  · change p = _
    rw [← hcoeff, hsplit, hquot]

end EpsilonEridani.MvPolynomial
