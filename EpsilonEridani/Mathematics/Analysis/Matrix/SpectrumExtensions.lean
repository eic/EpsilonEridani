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

This file extends `Mathlib.Analysis.Matrix.Spectrum`. The Cauchy–Schwarz inequality for the
eigenvalues of an `n × n` Hermitian matrix `A` is `(tr A)² ≤ n tr A²`
(`Matrix.IsHermitian.sq_re_trace_le_card_mul_re_trace_sq`). For a matrix of unit trace it bounds
`tr A²` below by `1 / n`, the value at `A = 1 / n`.
-/

public section

namespace Matrix

/-- For a Hermitian `n × n` matrix, `(tr A)² ≤ n tr A²`. -/
theorem IsHermitian.sq_re_trace_le_card_mul_re_trace_sq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re A.trace ^ 2 ≤ Fintype.card n * RCLike.re (A ^ 2).trace := by
  rw [hA.trace_eq_sum_eigenvalues, hA.trace_pow_eq_sum_eigenvalues_pow]
  simpa only [← RCLike.ofReal_pow, ← RCLike.ofReal_sum, RCLike.ofReal_re, Finset.card_univ] using
    sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := hA.eigenvalues)

end Matrix
