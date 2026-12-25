/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Full rank of a square matrix through its determinant

Over an integral domain, a square matrix has full rank exactly when its determinant is nonzero
(`Matrix.rank_eq_card_iff_det_ne_zero`). Mathlib has the forward direction as
`Matrix.rank_of_det_ne_zero`; the converse goes through TauCeti's
`Matrix.rank_eq_card_iff_mulVec_injective` and Mathlib's `Matrix.nonsingular_iff_det_ne_zero`.
-/

public section

namespace Matrix

/-- Over an integral domain, a square matrix has rank equal to its size exactly when its
determinant is nonzero. -/
theorem rank_eq_card_iff_det_ne_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [IsDomain R] {A : Matrix n n R} : A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  rw [rank_eq_card_iff_mulVec_injective, mulVec_injective_iff, linearIndependent_col_iff,
    nonsingular_iff_det_ne_zero]

end Matrix
