/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Bilinear

import EpsilonEridani.Mathematics.Data.Matrix.Mul
import Mathlib.Algebra.Module.BigOperators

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
- `LinearMap.traceTrilinearMap`: a curried trace of three factors, with a linear map
  applied to each factor. The first two mapped factors are multiplied before the third.
- `Matrix.trace_transpose_mul_mul`: transposing all three factors reverses the order under
  the trace over a commutative semiring.
- `Matrix.trace_map_algebraMap_mul_comm`: a factor from the base semiring moves cyclically
  under the trace.
- `Matrix.trace_map_smul_mul_map_smul_mul_map_smul`: the trace of three entrywise-scaled matrices
  factors into the base trace and the ordered product of the scaling coefficients.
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

/-- Transposing the three factors of a trace reverses their order. -/
theorem trace_transpose_mul_mul {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p]
    [NonUnitalCommSemiring R] (X : Matrix m n R) (Y : Matrix p m R) (Z : Matrix n p R) :
    (Xᵀ * Yᵀ * Zᵀ).trace = (X * (Z * Y)).trace := by
  rw [Matrix.mul_assoc, ← transpose_mul Z Y, trace_transpose_mul]

variable {ι κ η R A : Type*} [CommSemiring R]

/-- A factor coming from the base semiring commutes with the other factor under the trace. -/
theorem trace_map_algebraMap_mul_comm [Semiring A] [Algebra R A] [Fintype ι] [Fintype κ]
    (U : Matrix ι κ R)
    (X : Matrix κ ι A) :
    (U.map (algebraMap R A) * X).trace = (X * U.map (algebraMap R A)).trace := by
  rw [← trace_transpose (U.map (algebraMap R A) * X), transpose_map_algebraMap_mul,
    Matrix.transpose_map, trace_transpose_mul]

/-- The trace of three matrices weighted entrywise by algebra elements factors through the
trace over the base semiring and preserves the order of the algebra elements. -/
theorem trace_map_smul_mul_map_smul_mul_map_smul [Fintype ι] [Fintype κ] [Fintype η]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (X : Matrix ι κ R) (Y : Matrix κ η R) (Z : Matrix η ι R) (a b d : A) :
    (X.map (· • a) * Y.map (· • b) * Z.map (· • d)).trace =
      (X * Y * Z).trace • (a * b * d) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Finset.sum_mul, smul_mul_smul_comm, Finset.sum_smul]

end Matrix

namespace LinearMap

open Matrix

variable {ι κ η R A : Type*} [Fintype ι] [Fintype κ] [Fintype η] [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The curried trilinear map `trace ((f X * g Y) * h Z)`. The first two mapped factors
are multiplied before the third. -/
def traceTrilinearMap (f : Matrix ι κ A →ₗ[R] Matrix ι κ A)
    (g : Matrix κ η A →ₗ[R] Matrix κ η A) (h : Matrix η ι A →ₗ[R] Matrix η ι A) :
    Matrix ι κ A →ₗ[R] Matrix κ η A →ₗ[R] Matrix η ι A →ₗ[R] A :=
  let traceMul := ((mulLinearMap R).compr₂ (Matrix.traceLinearMap ι R A)).compl₂ h
  ((mulLinearMap R).compl₁₂ f g).compr₂ traceMul

/-- Evaluating the curried trace multiplies the first two mapped factors before the third. -/
@[simp]
theorem traceTrilinearMap_apply (f : Matrix ι κ A →ₗ[R] Matrix ι κ A)
    (g : Matrix κ η A →ₗ[R] Matrix κ η A) (h : Matrix η ι A →ₗ[R] Matrix η ι A)
    (X : Matrix ι κ A) (Y : Matrix κ η A) (Z : Matrix η ι A) :
    traceTrilinearMap f g h X Y Z = (f X * g Y * h Z).trace := by
  simp only [traceTrilinearMap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.compl₂_apply, mulLinearMap_apply_apply, Matrix.traceLinearMap_apply]

end LinearMap
