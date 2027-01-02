/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Weighted Gram matrices of integral matrices

`Matrix.weightedGram` is the weighted Gram matrix obtained from an integral coefficient matrix.
Its determinant is invariant under unimodular row operations. Positive weights make it positive
definite when the rows are linearly independent over the reals. For symmetry the proof uses
TauCeti's `Matrix.IsSymm.mul_mul_transpose`. The construction applies to cycle matrices
in the first Symanzik determinant formula.
-/

public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

variable {ι κ : Type*} [Fintype κ]

/-- The weighted Gram matrix of an integral matrix, with one weight per column. -/
noncomputable def weightedGram (C : Matrix ι κ ℤ) (x : κ → R) : Matrix ι ι R :=
  letI := Classical.decEq κ
  let A := C.map (Int.castRingHom R)
  A * Matrix.diagonal x * Aᵀ

/-- The weighted Gram matrix factors through the diagonal matrix of column weights. -/
theorem weightedGram_def [DecidableEq κ] (C : Matrix ι κ ℤ) (x : κ → R) :
    weightedGram C x = C.map (Int.castRingHom R) * Matrix.diagonal x *
      (C.map (Int.castRingHom R))ᵀ := by
  unfold weightedGram
  rw [Subsingleton.elim (Classical.decEq κ) ‹DecidableEq κ›]

/-- Each Gram entry is the weighted sum of the products of the two row entries. -/
@[simp]
theorem weightedGram_apply (C : Matrix ι κ ℤ) (x : κ → R) (i j : ι) :
    weightedGram C x i j = ∑ e, (C i e : R) * x e * (C j e : R) := by
  classical
  rw [weightedGram_def, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

/-- Common scaling of the column weights scales the entire Gram matrix. -/
@[simp]
theorem weightedGram_smul (C : Matrix ι κ ℤ) (t : R) (x : κ → R) :
    C.weightedGram (t • x) = t • C.weightedGram x := by
  ext i j
  simp only [weightedGram_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun e _ => by ac_rfl

/-- A ring homomorphism sends the weighted Gram matrix to the Gram matrix of the mapped weights. -/
@[simp]
theorem _root_.RingHom.map_weightedGram {S : Type*} [CommRing S] (f : R →+* S)
    (C : Matrix ι κ ℤ) (x : κ → R) :
    (weightedGram C x).map f = weightedGram C (f ∘ x) := by
  classical
  simp only [weightedGram_def, Matrix.map_mul, Matrix.transpose_map,
    Matrix.diagonal_map (map_zero f), Matrix.map_map_intCastRingHom, Function.comp_def]

/-- The weighted Gram matrix is symmetric over any commutative coefficient ring. -/
theorem isSymm_weightedGram (C : Matrix ι κ ℤ) (x : κ → R) :
    (weightedGram C x).IsSymm := by
  classical
  rw [weightedGram_def]
  exact (isSymm_diagonal x).mul_mul_transpose (C.map (Int.castRingHom R))

/-- Left multiplication of the coefficient matrix transforms its Gram matrix by congruence. -/
theorem weightedGram_mul {ι' : Type*} [Fintype ι] (U : Matrix ι' ι ℤ)
    (C : Matrix ι κ ℤ) (x : κ → R) :
    weightedGram (U * C) x = U.map (Int.castRingHom R) * weightedGram C x *
      (U.map (Int.castRingHom R))ᵀ := by
  classical
  simp only [weightedGram_def, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]

/-- A unimodular row transformation preserves the weighted Gram determinant. -/
theorem det_weightedGram_mul_of_isUnit [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ)
    (C : Matrix ι κ ℤ) (x : κ → R) (hU : IsUnit U.det) :
    (weightedGram (U * C) x).det = (weightedGram C x).det := by
  have hcast : (U.map (Int.castRingHom R)).det = (U.det : R) :=
    ((Int.castRingHom R).map_det U).symm
  simp only [weightedGram_mul, det_mul, det_transpose, hcast]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]

/-- With positive column weights, the Gram matrix of real-linearly independent rows is
positive definite. -/
theorem posDef_weightedGram (C : Matrix ι κ ℤ)
    (hC : LinearIndependent ℝ (C.map (Int.castRingHom ℝ)).row) {x : κ → ℝ}
    (hx : ∀ e, 0 < x e) : (weightedGram C x).PosDef := by
  classical
  have := hC.finite
  have := Fintype.ofFinite ι
  rw [weightedGram_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.diagonal hx).mul_mul_conjTranspose_same (vecMul_injective_iff.mpr hC)

end Matrix
