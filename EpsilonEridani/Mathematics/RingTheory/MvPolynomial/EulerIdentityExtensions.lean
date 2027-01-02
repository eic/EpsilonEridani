/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Euler's identity on a finite set of variables

A homogeneous polynomial in an arbitrary variable type satisfies Euler's identity when
summed over any finite set that contains its variables.
-/

public section

open Finset

namespace MvPolynomial.IsHomogeneous

/-- Euler's identity can be summed over any finite set containing the polynomial's variables,
even when the ambient type of variables is infinite. -/
theorem sum_X_mul_pderiv_eq_of_vars_subset {σ R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) {S : Set σ} [Fintype S]
    (hvars : (↑P.vars : Set σ) ⊆ S) :
    ∑ i : S, X i.val * pderiv i.val P = n • P := by
  classical
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset_range P
    (Subtype.val : S → σ) Subtype.val_injective (by simpa only [Subtype.range_coe] using hvars)
  have hhom := (rename_isHomogeneous_iff Subtype.val_injective).mp (hP'.symm ▸ hP)
  have h := congrArg (rename (Subtype.val : S → σ)) hhom.sum_X_mul_pderiv
  simpa only [map_sum, map_mul, rename_X, ← pderiv_rename Subtype.val_injective,
    hP', map_nsmul] using h

/-- Evaluating Euler's identity over a finite set containing the polynomial's variables. -/
theorem sum_mul_eval_pderiv_eq_of_vars_subset {σ R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) {S : Set σ} [Fintype S]
    (hvars : (↑P.vars : Set σ) ⊆ S) (x : σ → R) :
    ∑ i : S, x i * eval x (pderiv i.val P) = n * eval x P := by
  simpa only [map_sum, map_mul, eval_X, map_nsmul, nsmul_eq_mul, map_natCast] using
    congrArg (eval x) (hP.sum_X_mul_pderiv_eq_of_vars_subset hvars)

end MvPolynomial.IsHomogeneous
