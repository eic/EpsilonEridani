/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace identities for matrices

This file extends `Mathlib.LinearAlgebra.Matrix.Trace` with further trace identities, in the
same spirit as that file.

Contracting a matrix `X` with a symmetric matrix `A` sees only the symmetric part of `X`:
`trace (A * Xᵀ) = trace (A * X)`. Taking the trace of a tensor with two lower indices against
a symmetric metric, as in the trace of an energy-momentum tensor, is such a contraction.

The trace of a product of two sums over multisets is the double sum of the traces of the products.

## Main results

- `Matrix.IsSymm.trace_mul_transpose`: contracting with a symmetric `A`, `trace (A * X)` only
  sees the symmetric part of `X`.
- `Matrix.IsSymm.trace_mul_mul_mul_transpose_comm`: the full contraction
  `trace (A * X * A * Yᵀ)` of two tensors through a symmetric `A` is symmetric in `X` and `Y`.
- `Matrix.trace_sum_map_mul_sum_map`: `trace ((∑ a ∈ s, M a) * ∑ b ∈ t, N b)` is
  `∑ a ∈ s, ∑ b ∈ t, trace (M a * N b)` for multisets `s` and `t`.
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

/-- The trace of a product of two sums over multisets is the double sum of the traces of the
products. -/
theorem trace_sum_map_mul_sum_map {α β m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] (s : Multiset α) (t : Multiset β) (M : α → Matrix m n R)
    (N : β → Matrix n m R) : trace ((s.map M).sum * (t.map N).sum) =
      (s.map fun a => (t.map fun b => trace (M a * N b)).sum).sum := by
  have h (A : Matrix m n R) :
      trace (A * (t.map N).sum) = (t.map fun b => trace (A * N b)).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b t ih => simp [Matrix.mul_add, trace_add, ih]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Matrix.add_mul, trace_add, ih, h]

end Matrix
