/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Continuous linear maps of matrices on finite coordinate spaces

The continuous linear map associated with `Matrix.mulVecLin` acts by matrix-vector
multiplication and respects scalar multiplication of the matrix.
-/

public section

namespace Matrix

variable {𝕜 m : Type*} [NontriviallyNormedField 𝕜]

/-- The continuous linear map associated with matrix multiplication acts by `mulVec`. -/
@[simp]
theorem mulVecLin_toContinuousLinearMap_apply {n : Type*} [Fintype n] [CompleteSpace 𝕜]
    (A : Matrix m n 𝕜) (v : n → 𝕜) : A.mulVecLin.toContinuousLinearMap v = A *ᵥ v := by
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]

/-- Scaling a matrix scales its continuous linear map of multiplication. -/
theorem smul_mulVecLin_toContinuousLinearMap {n : Type*} [Fintype n] [CompleteSpace 𝕜]
    (A : Matrix m n 𝕜) (t : 𝕜) :
    (t • A).mulVecLin.toContinuousLinearMap = t • A.mulVecLin.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  simp

end Matrix
