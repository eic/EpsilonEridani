/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Extensions to `Mathlib.Analysis.InnerProductSpace.Basic`

* `EpsilonEridani.norm_add_pow_four_real`: the expansion of `‖x + y‖⁴` in a real inner product
  space, the fourth-power analogue of Mathlib's `norm_add_sq_real`.
-/

public section

open scoped RealInnerProductSpace

namespace EpsilonEridani

/-- The expansion of `‖x + y‖⁴` in a real inner product space. The last two terms are the ones of
odd degree in each of the vectors. -/
theorem norm_add_pow_four_real {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x + y‖ ^ 4 = ‖x‖ ^ 4 + ‖y‖ ^ 4 + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) + 4 * ⟪x, y⟫ ^ 2 +
      4 * (‖x‖ ^ 2 * ⟪x, y⟫) + 4 * (‖y‖ ^ 2 * ⟪x, y⟫) := by
  calc ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 := by ring
    _ = (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2) ^ 2 := by rw [norm_add_sq_real]
    _ = _ := by ring

end EpsilonEridani
