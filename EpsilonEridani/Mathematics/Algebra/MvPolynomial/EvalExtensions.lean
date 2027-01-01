/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Positivity of polynomials with nonnegative coefficients

A multivariate polynomial with nonnegative coefficients is a sum of nonnegative terms at a point
with positive coordinates. Its value there is positive unless it is the zero polynomial. This is the
strict form of `MvPolynomial.eval_nonneg_of_coeff_nonneg`.
-/

public section

namespace MvPolynomial

/-- A polynomial with nonnegative coefficients is positive at a point where the coordinates of its
variables are positive if and only if it is not the zero polynomial. -/
theorem eval_pos_iff_of_coeff_nonneg {σ R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {P : MvPolynomial σ R} (hP : ∀ m, 0 ≤ P.coeff m) {x : σ → R}
    (hx : ∀ i ∈ P.vars, 0 < x i) : 0 < eval x P ↔ P ≠ 0 := by
  refine ⟨fun h h₀ => by simp [h₀] at h, fun h => ?_⟩
  rw [eval_eq]
  refine Finset.sum_pos (fun m hm => ?_) (support_nonempty.mpr h)
  exact mul_pos ((hP m).lt_of_ne' (mem_support_iff.mp hm))
    (Finset.prod_pos fun i hi => pow_pos (hx i ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)) _)

end MvPolynomial
