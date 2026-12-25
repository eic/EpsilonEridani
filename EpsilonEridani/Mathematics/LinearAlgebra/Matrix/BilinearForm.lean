/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Bilinear forms of outer products

The bilinear form of an outer product factors as the product of two dot products.
-/

public section

namespace EpsilonEridani

open Matrix

/-- Evaluation of the bilinear form of an outer product. -/
theorem toBilin'_vecMulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (a b u v : n → R) : (vecMulVec a b).toBilin' u v = (u ⬝ᵥ a) * (b ⬝ᵥ v) := by
  simp [toBilin'_apply', dotProduct_mulVec, vecMul_vecMulVec]

end EpsilonEridani
