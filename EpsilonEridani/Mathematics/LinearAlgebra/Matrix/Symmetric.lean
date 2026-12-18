/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Antisymmetric matrices

This file extends `Mathlib.LinearAlgebra.Matrix.Symmetric` with the entrywise form of
antisymmetry, the counterpart of `Matrix.IsSymm.apply`, and with the invariance of antisymmetry
under congruence. Field strengths and the generators of rotations are antisymmetric matrices,
`Aᵀ = -A`.

## Main results

- `Matrix.apply_eq_neg_of_transpose_eq_neg`: the entries of an antisymmetric matrix change sign
  when the indices are exchanged.
- `EpsilonEridani.mulVec_dotProduct_eq_neg_of_transpose_eq_neg`: transferring an antisymmetric
  matrix across a dot product changes its sign.
- `Matrix.transpose_transpose_mul_mul_eq_neg`: a congruence `Aᵀ * B * A` of an antisymmetric
  matrix `B` is antisymmetric.
-/

public section

namespace Matrix

/-- The entries of an antisymmetric matrix, `Aᵀ = -A`, change sign when the indices are exchanged:
`A j i = -A i j`. -/
theorem apply_eq_neg_of_transpose_eq_neg {m α : Type*} [Neg α] {A : Matrix m m α} (h : Aᵀ = -A)
    (i j : m) : A j i = -A i j := by
  simpa using Matrix.ext_iff.2 h i j

/-- A congruence `Aᵀ * B * A` of an antisymmetric matrix `B` is antisymmetric. For a symmetric
inverse metric `A = g⁻¹`, this says that raising both indices of an antisymmetric tensor keeps it
antisymmetric. -/
theorem transpose_transpose_mul_mul_eq_neg {m n α : Type*} [Fintype m] [CommRing α]
    {B : Matrix m m α} (hB : Bᵀ = -B) (A : Matrix m n α) :
    (Aᵀ * B * A)ᵀ = -(Aᵀ * B * A) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hB, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

end Matrix

namespace EpsilonEridani

open Matrix

/-- Transferring an antisymmetric matrix across a dot product changes its sign. -/
theorem mulVec_dotProduct_eq_neg_of_transpose_eq_neg {m α : Type*} [Fintype m]
    [NonUnitalCommRing α] {A : Matrix m m α} (hA : Aᵀ = -A) (u v : m → α) :
    (A *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ A *ᵥ v) := by
  rw [dotProduct_comm (A *ᵥ u) v, ← dotProduct_transpose_mulVec, hA, neg_mulVec,
    dotProduct_neg]

end EpsilonEridani
