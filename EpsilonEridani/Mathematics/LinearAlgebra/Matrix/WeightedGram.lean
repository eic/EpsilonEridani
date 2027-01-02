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

`Matrix.loopMatrix` is the weighted Gram matrix obtained from an integral coefficient matrix.
Its determinant is invariant under unimodular row operations. Positive weights make it positive
definite when the rows are linearly independent over the reals. For symmetry the proof uses
TauCeti's `Matrix.IsSymm.mul_mul_transpose`.
-/

public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

variable {ι κ : Type*} [Fintype κ]

/-- The weighted Gram matrix of an integral cycle matrix, with one weight per edge. -/
noncomputable def loopMatrix (C : Matrix ι κ ℤ) (x : κ → R) : Matrix ι ι R :=
  letI := Classical.decEq κ
  let A := C.map (Int.castRingHom R)
  A * Matrix.diagonal x * Aᵀ

/-- The loop matrix factors through the diagonal matrix of edge weights. -/
theorem loopMatrix_def [DecidableEq κ] (C : Matrix ι κ ℤ) (x : κ → R) :
    loopMatrix C x = C.map (Int.castRingHom R) * Matrix.diagonal x *
      (C.map (Int.castRingHom R))ᵀ := by
  unfold loopMatrix
  rw [Subsingleton.elim (Classical.decEq κ) ‹DecidableEq κ›]

/-- Each loop-matrix entry is the sum of the products of the two cycle coefficients
weighted by the corresponding edge parameters. -/
@[simp]
theorem loopMatrix_apply (C : Matrix ι κ ℤ) (x : κ → R) (i j : ι) :
    loopMatrix C x i j = ∑ e, (C i e : R) * x e * (C j e : R) := by
  classical
  rw [loopMatrix_def, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

/-- A ring homomorphism sends the loop matrix to the loop matrix of the mapped weights. -/
@[simp]
theorem _root_.RingHom.map_loopMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (C : Matrix ι κ ℤ) (x : κ → R) :
    (loopMatrix C x).map f = loopMatrix C (f ∘ x) := by
  classical
  simp only [loopMatrix_def, Matrix.map_mul, Matrix.transpose_map,
    Matrix.diagonal_map (map_zero f), Matrix.map_map_intCastRingHom, Function.comp_def]

/-- The loop matrix is symmetric over any commutative coefficient ring. -/
theorem isSymm_loopMatrix (C : Matrix ι κ ℤ) (x : κ → R) :
    (loopMatrix C x).IsSymm := by
  classical
  rw [loopMatrix_def]
  exact (isSymm_diagonal x).mul_mul_transpose (C.map (Int.castRingHom R))

/-- Left multiplication of the cycle matrix transforms the loop matrix by congruence. -/
theorem loopMatrix_mul {ι' : Type*} [Fintype ι] (U : Matrix ι' ι ℤ)
    (C : Matrix ι κ ℤ) (x : κ → R) :
    loopMatrix (U * C) x = U.map (Int.castRingHom R) * loopMatrix C x *
      (U.map (Int.castRingHom R))ᵀ := by
  classical
  simp only [loopMatrix_def, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]

/-- A unimodular change of the integral cycle basis preserves the loop determinant. -/
theorem det_loopMatrix_mul_of_isUnit [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ)
    (C : Matrix ι κ ℤ) (x : κ → R) (hU : IsUnit U.det) :
    (loopMatrix (U * C) x).det = (loopMatrix C x).det := by
  have hcast : (U.map (Int.castRingHom R)).det = (U.det : R) :=
    ((Int.castRingHom R).map_det U).symm
  simp only [loopMatrix_mul, det_mul, det_transpose, hcast]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]

/-- At positive edge weights, the loop matrix of linearly independent cycles is positive
definite. -/
theorem posDef_loopMatrix (C : Matrix ι κ ℤ)
    (hC : LinearIndependent ℝ (C.map (Int.castRingHom ℝ)).row) {x : κ → ℝ}
    (hx : ∀ e, 0 < x e) : (loopMatrix C x).PosDef := by
  classical
  have := hC.finite
  have := Fintype.ofFinite ι
  rw [loopMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.diagonal hx).mul_mul_conjTranspose_same (vecMul_injective_iff.mpr hC)

end Matrix
