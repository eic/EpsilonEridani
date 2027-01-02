/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial

/-!
# Relabeling matrix row polynomials

Renaming the variables of a row polynomial relabels the column weights in its evaluation.
This follows from Mathlib's `MvPolynomial.eval_rename` and `Matrix.toMvPolynomial_eval_eq_apply`.
-/

public section

open Finset MvPolynomial

namespace Matrix

/-- Evaluating a renamed row polynomial pairs the row entries with the labeled column weights. -/
theorem eval_rename_toMvPolynomial_eq_sum {ι κ β R : Type*} [Fintype κ] [CommSemiring R]
    (A : Matrix ι κ R) (i : ι) (label : κ → β) (x : β → R) :
    eval x (rename label (A.toMvPolynomial i)) = ∑ e, x (label e) * A i e := by
  simp only [eval_rename, toMvPolynomial_eval_eq_apply, mulVec, dotProduct, Function.comp_apply,
    mul_comm]

end Matrix
