/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The polynomial Laplacian on power sums

The second power sum is the sum of squares. The Laplacian of any power sum is again a
multiple of a power sum, by TauCeti's `MvPolynomial.laplacian_X_pow_mul`.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [Fintype σ]

/-- The second power sum is the sum-of-squares polynomial `∑ i, X i ^ 2` denoted by `normSq`. -/
theorem psum_two_eq_normSq [CommSemiring R] : psum σ R 2 = normSq σ R := by
  rw [psum, normSq_def]

/-- The Laplacian of the `k`-th power sum is `k (k - 1)` times the `(k - 2)`-nd power sum,
with zero coefficient for `k < 2`. -/
@[simp↓] theorem laplacian_psum [CommSemiring R] (k : ℕ) :
    laplacian (psum σ R k) = (k * (k - 1)) • psum σ R (k - 2) := by
  simp only [psum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using laplacian_X_pow_mul i (h := (1 : MvPolynomial σ R))
    (by simpa using laplacian_C (1 : R)) (by simp) k

end EpsilonEridani
