/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.Set.Card
import EpsilonEridani.Mathematics.Data.Set.Card

/-!
# Indicator weights and weighted homogeneous components below a given weight

This file extends `Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous`. Mathlib writes every
polynomial as the finite sum of its weighted homogeneous components, as a `finsum` over all
weights (`MvPolynomial.sum_weightedHomogeneousComponent`). When the components vanish from weight
`n` on, the sum runs over the weights below `n`, as a `Finset.range` sum. This is the form in which
a rescaling of the variables, which multiplies the component of weight `k` by `c ^ k`
(`MvPolynomial.IsWeightedHomogeneous.aeval_pow_mul` in TauCeti), becomes a polynomial in `c`.

For the weight `S.indicator 1` counting the variables in a set `S`, a squarefree monomial
`∏ i ∈ s, X i` has weight the number of its variables in `S`.

## Main results

* `MvPolynomial.isWeightedHomogeneous_prod_X_indicator`: `∏ i ∈ s, X i` has weight `|s ∩ S|` for
  the weight `S.indicator 1`.
* `MvPolynomial.sum_range_weightedHomogeneousComponent`: a polynomial whose components vanish from
  weight `n` on is the sum of its components of weight below `n`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- For the weight `S.indicator 1` counting the variables in `S`, the squarefree monomial
`∏ i ∈ s, X i` is weighted homogeneous of weight the number of elements of `s` in `S`. -/
theorem isWeightedHomogeneous_prod_X_indicator (s : Finset σ) (S : Set σ) :
    IsWeightedHomogeneous (S.indicator 1) (∏ i ∈ s, (X i : MvPolynomial σ R))
      ((s : Set σ) ∩ S).ncard := by
  classical
  convert IsWeightedHomogeneous.prod s _ _ fun i _ => isWeightedHomogeneous_X R _ i using 1
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, Nat.cast_id,
    EpsilonEridani.card_filter_mem_eq_ncard_inter]

/-- A polynomial whose weighted homogeneous components vanish from weight `n` on is the sum of its
components of weight below `n`. -/
theorem sum_range_weightedHomogeneousComponent {w : σ → ℕ} {φ : MvPolynomial σ R} {n : ℕ}
    (h : ∀ k, n ≤ k → weightedHomogeneousComponent w k φ = 0) :
    ∑ k ∈ Finset.range n, weightedHomogeneousComponent w k φ = φ := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
  simpa using fun hnk => hk (h k hnk)

end MvPolynomial
