/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted homogeneous components below a given weight

This file extends `Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous`. Mathlib writes every
polynomial as the finite sum of its weighted homogeneous components, as a `finsum` over all
weights (`MvPolynomial.sum_weightedHomogeneousComponent`). When the components vanish from weight
`n` on, the sum runs over the weights below `n`, as a `Finset.range` sum. This is the form in which
a rescaling of the variables, which multiplies the component of weight `k` by `c ^ k`
(`MvPolynomial.IsWeightedHomogeneous.aeval_pow_mul` in TauCeti), becomes a polynomial in `c`.

## Main results

* `MvPolynomial.sum_range_weightedHomogeneousComponent`: a polynomial whose components vanish from
  weight `n` on is the sum of its components of weight below `n`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial whose weighted homogeneous components vanish from weight `n` on is the sum of its
components of weight below `n`. -/
theorem sum_range_weightedHomogeneousComponent {w : σ → ℕ} {φ : MvPolynomial σ R} {n : ℕ}
    (h : ∀ k, n ≤ k → weightedHomogeneousComponent w k φ = 0) :
    ∑ k ∈ Finset.range n, weightedHomogeneousComponent w k φ = φ := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
  simpa using fun hnk => hk (h k hnk)

end MvPolynomial
