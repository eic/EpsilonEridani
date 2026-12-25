/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Full rank of a square matrix through its determinant

Over a field, a square matrix has full rank exactly when its determinant is nonzero
(`Matrix.rank_eq_card_iff_det_ne_zero`). Mathlib has the forward direction as
`Matrix.rank_of_det_ne_zero`.
-/

public section

namespace Matrix

/-- Over a field, a square matrix has rank equal to its size exactly when its determinant is
nonzero. -/
theorem rank_eq_card_iff_det_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} : A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card]

end Matrix
