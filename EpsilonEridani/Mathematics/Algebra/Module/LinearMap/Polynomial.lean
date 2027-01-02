/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Relabeling matrix row polynomials

Renaming the variables of a row polynomial amounts to relabeling its columns before evaluation.
-/

public section

open MvPolynomial

namespace Matrix

variable {ι κ σ R : Type*} [Fintype κ] [CommSemiring R]

/-- Evaluation after relabeling the variables of a row polynomial precomposes the
evaluation point with the label map. -/
@[simp]
theorem eval_rename_toMvPolynomial (A : Matrix ι κ R) (i : ι) (label : κ → σ)
    (x : σ → R) :
    eval x (rename label (A.toMvPolynomial i)) = (A *ᵥ (x ∘ label)) i := by
  rw [eval_rename, toMvPolynomial_eval_eq_apply]

/-- Relabeling the variables of a row polynomial gives a sum of the relabeled monomials. -/
theorem rename_toMvPolynomial_eq_sum (A : Matrix ι κ R) (i : ι) (label : κ → σ) :
    rename label (A.toMvPolynomial i) = ∑ j, C (A i j) * X (label j) := by
  simp only [toMvPolynomial_eq_sum_smul_X, MvPolynomial.smul_eq_C_mul, map_sum,
    map_mul, rename_C, rename_X]

end Matrix
