/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Extensions of the Weinstein–Aronszajn identity

The identity `det (1 - A B) = det (1 - B A)` for rectangular matrices
(`Matrix.det_one_sub_mul_comm`), combined with the conjugate transpose.

## Main results

* `Matrix.det_one_sub_conjTranspose_mul_conjTranspose`: `det (1 - Aᴴ Bᴴ)` is the star of
  `det (1 - A B)`, over any commutative star ring.
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
  [StarRing R]

/-- The determinant of `1 - Aᴴ Bᴴ` is the star of the determinant of `1 - A B`, for rectangular
matrices `A` and `B` over any commutative star ring. -/
theorem det_one_sub_conjTranspose_mul_conjTranspose (A : Matrix m n R) (B : Matrix n m R) :
    (1 - Aᴴ * Bᴴ).det = star ((1 - A * B).det) := by
  have h : 1 - Aᴴ * Bᴴ = (1 - B * A)ᴴ := by
    rw [← conjTranspose_mul, conjTranspose_sub, conjTranspose_one]
  rw [h, det_conjTranspose, det_one_sub_mul_comm B A]

end Matrix
