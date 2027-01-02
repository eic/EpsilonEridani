/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Bilinear forms with matrix coefficients

The bilinear form of an outer product factors as the product of two dot products. Matrix
coefficients can also be transferred between the two arguments of a bilinear form under a
weighted sum.
-/

public section

namespace EpsilonEridani

open Matrix

/-- Evaluation of the bilinear form of an outer product. -/
theorem toBilin'_vecMulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (a b u v : n → R) : (vecMulVec a b).toBilin' u v = (u ⬝ᵥ a) * (b ⬝ᵥ v) := by
  simp [toBilin'_apply', dotProduct_mulVec, vecMul_vecMulVec]

end EpsilonEridani

open Finset

namespace Matrix

/-- Move a matrix-weighted sum from the second argument of a bilinear form to the first
argument, absorbing the weights into the matrix coefficients. -/
theorem sum_smul_bilinMap_sum_smul {ι κ R M N P : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (A : Matrix ι κ R)
    (B : M →ₗ[R] N →ₗ[R] P) (x : κ → R) (q : κ → M) (v : ι → N) :
    ∑ e, x e • B (q e) (∑ i, A i e • v i) =
      ∑ i, B (∑ e, (A i e * x e) • q e) (v i) := by
  simp only [map_sum, map_smul, smul_sum, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by rw [smul_smul, mul_comm (x e)]

end Matrix
