/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Notation.Indicator

/-!
# Products of variables and common monomial factors

A product of distinct variables indexed by a finite set is a squarefree monomial. Its exponent
is the indicator function of the indexing set.

A finite sum of monomials with a common lower bound on their exponents factors by that monomial.
The constant term after factoring is the sum of coefficients at the lower bound.
-/

public section

namespace EpsilonEridani.MvPolynomial

open _root_.MvPolynomial

open scoped Classical in
/-- The product of variables in a finite set has coefficient `1` at the indicator exponent
and coefficient `0` at every other exponent. -/
theorem coeff_finprod_X {α R : Type*} [CommSemiring R] (s : Set α) (hs : s.Finite)
    (n : α →₀ ℕ) :
    (∏ᶠ e ∈ s, (X e : MvPolynomial α R)).coeff n = if ⇑n = s.indicator 1 then 1 else 0 := by
  have hind : ⇑(Finsupp.indicator hs.toFinset fun _ _ => 1) = s.indicator 1 := by
    ext x
    simp [Finsupp.indicator_apply, Set.indicator_apply]
  rw [finprod_mem_eq_finite_toFinset_prod _ hs]
  simpa only [pow_one, ← DFunLike.coe_fn_eq, hind] using
    coeff_prod_X_pow (R := R) n (fun _ => 1) hs.toFinset

open scoped Classical in
/-- Factoring a common monomial from a finite sum of monomials leaves a constant term
given by the coefficients at the factored exponent and a remainder with zero constant term. -/
theorem exists_sum_monomial_eq_monomial_mul {κ σ R : Type*} [CommSemiring R]
    (s : Finset κ) (d : κ → σ →₀ ℕ) (c : κ → R) (m : σ →₀ ℕ)
    (hm : ∀ i ∈ s, m ≤ d i) :
    ∃ P : MvPolynomial σ R, constantCoeff P = 0 ∧
      ∑ i ∈ s, monomial (d i) (c i) =
        monomial m 1 * (C (∑ i ∈ s with d i = m, c i) + P) := by
  refine ⟨∑ i ∈ s with d i ≠ m, monomial (d i - m) (c i), ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨his, hin⟩ := Finset.mem_filter.mp hi
    rw [constantCoeff_monomial, ite_eq_right]
    exact fun h => (hin (le_antisymm (tsub_eq_zero_iff_le.mp h) (hm i his))).elim
  · rw [← Finset.sum_filter_add_sum_filter_not s (fun i => d i = m), mul_add,
      ← monomial_zero', monomial_mul_monomial, add_zero, one_mul, map_sum,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [monomial_mul_monomial, add_tsub_cancel_of_le (hm i (Finset.mem_filter.mp hi).1),
        one_mul]

end EpsilonEridani.MvPolynomial
