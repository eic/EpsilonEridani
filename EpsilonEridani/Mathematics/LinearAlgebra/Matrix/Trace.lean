/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace identities for matrices

This file extends `Mathlib.LinearAlgebra.Matrix.Trace` with further trace identities, in the
same spirit as that file.

Contracting a matrix `X` with a symmetric matrix `A` sees only the symmetric part of `X`:
`trace (A * Xᵀ) = trace (A * X)`. Taking the trace of a tensor with two lower indices against
a symmetric metric, as in the trace of an energy-momentum tensor, is such a contraction.

## Main results

- `Matrix.IsSymm.trace_mul_transpose`: contracting with a symmetric `A`, `trace (A * X)` only
  sees the symmetric part of `X`.
- `Matrix.IsSymm.trace_mul_mul_mul_transpose_comm`: the full contraction
  `trace (A * X * A * Yᵀ)` of two tensors through a symmetric `A` is symmetric in `X` and `Y`.
- `Matrix.re_trace_ofReal_smul`: rescaling a complex matrix by a real number rescales the real
  part of its trace.
-/

public section

namespace Matrix

/-- Contracting with a symmetric matrix sees only the symmetric part of a tensor:
`trace (A * Xᵀ) = trace (A * X)` for `A` symmetric. -/
theorem IsSymm.trace_mul_transpose {n R : Type*} [Fintype n] [AddCommMonoid R] [Mul R]
    {A : Matrix n n R} (hA : A.IsSymm) (X : Matrix n n R) : trace (A * Xᵀ) = trace (A * X) := by
  conv_lhs => rw [← hA.eq]
  exact trace_transpose_mul A X

/-- The full contraction `X_{αβ} Y^{αβ} = trace (A * X * A * Yᵀ)` of two tensors with two lower
indices, the indices raised by a symmetric `A`, is symmetric in the two tensors. -/
theorem IsSymm.trace_mul_mul_mul_transpose_comm {n R : Type*} [Fintype n] [CommSemiring R]
    {A : Matrix n n R} (hA : A.IsSymm) (X Y : Matrix n n R) :
    trace (A * X * A * Yᵀ) = trace (A * Y * A * Xᵀ) := by
  simpa [Matrix.mul_assoc, transpose_mul, hA.eq] using (hA.trace_mul_transpose (X * A * Yᵀ)).symm

/-- Rescaling a complex matrix by a real number `c` rescales the real part of its trace by `c`. -/
theorem re_trace_ofReal_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℂ) :
    ((c : ℂ) • A).trace.re = c * A.trace.re := by
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

end Matrix
