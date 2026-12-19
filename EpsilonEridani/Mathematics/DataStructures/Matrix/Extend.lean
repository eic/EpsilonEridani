/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Bilinear forms on vectors extended by zero

For an injective `e : κ → ι`, the vector `Function.extend e c 0 : ι → R` places the entries of
`c : κ → R` on the range of `e` and is zero elsewhere. Pairing it with any vector therefore only
sees the entries on the range of `e`. Mathlib records that fact for each factor of `⬝ᵥ`
(`Matrix.extend_zero_dotProduct`, `Matrix.dotProduct_extend_zero`) and for `*ᵥ`
(`Matrix.mulVec_extend_zero`); this file combines them for bilinear forms. It is the linear algebra
relating a bilinear form on a reindexed family to the bilinear form on the whole family.

## Main results

* `Function.Injective.extend_zero_dotProduct_mulVec_extend_zero`: the bilinear form of `M` on
  `Function.extend e c 0` and `Function.extend e' c' 0` is the bilinear form of
  `M.submatrix e e'` on `c` and `c'`.
-/

public section

namespace Function.Injective

open Matrix

variable {ι ι' κ κ' R : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [NonUnitalNonAssocSemiring R] {e : κ → ι} {e' : κ' → ι'}

/-- The bilinear form of a matrix on two vectors extended by zero along injections is the bilinear
form of the submatrix along the injections on the vectors. -/
theorem extend_zero_dotProduct_mulVec_extend_zero (he : Injective e) (he' : Injective e')
    (M : Matrix ι ι' R) (c : κ → R) (c' : κ' → R) :
    extend e c 0 ⬝ᵥ M *ᵥ extend e' c' 0 = c ⬝ᵥ M.submatrix e e' *ᵥ c' := by
  rw [extend_zero_dotProduct he, mulVec_extend_zero he']
  refine congrArg (c ⬝ᵥ ·) (funext fun k ↦ ?_)
  simp only [comp_apply, mulVec, submatrix_apply, id_eq]

end Function.Injective
