/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Relabeling matrix row polynomials

Renaming the variables of a row polynomial relabels the column variables in its linear expansion.
The expansion uses TauCeti's `Matrix.toMvPolynomial_eq_sum_smul_X`.
-/

public section

open Finset MvPolynomial

namespace Matrix

/-- Renaming a row polynomial replaces each column variable by the corresponding labeled one. -/
theorem rename_toMvPolynomial_eq_sum {ι κ β R : Type*} [Fintype κ] [CommSemiring R]
    (A : Matrix ι κ R) (i : ι) (label : κ → β) :
    rename label (A.toMvPolynomial i) = ∑ e, C (A i e) * X (label e) := by
  simp only [toMvPolynomial_eq_sum_smul_X, MvPolynomial.smul_eq_C_mul, map_sum, map_mul,
    rename_C, rename_X]

end Matrix
