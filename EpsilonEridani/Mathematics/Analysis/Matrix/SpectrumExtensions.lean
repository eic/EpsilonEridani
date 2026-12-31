/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The trace of a Hermitian matrix against the trace of its square

This file extends `Mathlib.Analysis.Matrix.Spectrum`. The Cauchy–Schwarz inequality for the nonzero
eigenvalues of a Hermitian matrix `A` is `(tr A)² ≤ rank A * tr A²`
(`Matrix.IsHermitian.sq_re_trace_le_rank_mul_re_trace_mul_self`). TauCeti's
`Matrix.sq_trace_le_card_mul_trace_mul_self` is the bound with the size of the matrix in place of
its rank, for symmetric matrices over an ordered field.
-/

public section

namespace Matrix

open Finset

/-- For a Hermitian matrix, `(tr A)² ≤ rank A * tr A²`. -/
theorem IsHermitian.sq_re_trace_le_rank_mul_re_trace_mul_self {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re A.trace ^ 2 ≤ A.rank * RCLike.re (A * A).trace := by
  classical
  have hr : A.rank = #{i | hA.eigenvalues i ≠ 0} := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  -- Both power sums of the eigenvalues only see the nonzero ones.
  have h₁ : RCLike.re A.trace = ∑ i with hA.eigenvalues i ≠ 0, hA.eigenvalues i := by
    rw [hA.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re, sum_filter_ne_zero]
  have h₂ : RCLike.re (A * A).trace = ∑ i with hA.eigenvalues i ≠ 0, hA.eigenvalues i ^ 2 := by
    rw [← sq, hA.trace_pow_eq_sum_eigenvalues_pow, sum_filter_of_ne (by simp)]
    simp only [← RCLike.ofReal_pow, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  rw [hr, h₁, h₂]
  exact sq_sum_le_card_mul_sum_sq

end Matrix
