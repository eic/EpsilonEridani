/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hermitian matrices as self-adjoint operators on Euclidean space

Mathlib's `Matrix.isSymmetric_toEuclideanLin_iff` says that a square matrix `A` is Hermitian iff
the operator `Matrix.toEuclideanLin A` on `EuclideanSpace 𝕜 n` is symmetric. On a
finite-dimensional inner product space a symmetric operator is the same as a self-adjoint one
(`LinearMap.isSymmetric_iff_isSelfAdjoint`), so `A` is Hermitian iff `toEuclideanLin A` is
self-adjoint.

## Main results

* `Matrix.isSelfAdjoint_toEuclideanLin_iff`: `toEuclideanLin A` is self-adjoint iff `A` is
  Hermitian.
-/

public section

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A square matrix is Hermitian iff the corresponding operator on the Euclidean space is
self-adjoint. -/
@[simp]
theorem isSelfAdjoint_toEuclideanLin_iff : IsSelfAdjoint A.toEuclideanLin ↔ A.IsHermitian := by
  rw [← LinearMap.isSymmetric_iff_isSelfAdjoint, isSymmetric_toEuclideanLin_iff]

end Matrix
