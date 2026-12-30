/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Extensions to `Mathlib.Analysis.InnerProductSpace.Basic`

* `EpsilonEridani.inner_smul_self_right`: the inner product of a vector with a multiple of itself,
  over `ℝ` or `ℂ`. Mathlib has the real case, `real_inner_smul_self_right`.
* `EpsilonEridani.norm_add_pow_four_real`: the expansion of `‖x + y‖⁴` in a real inner product
  space, the fourth-power analogue of Mathlib's `norm_add_sq_real`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace EpsilonEridani

/-- The inner product of a vector with a multiple of itself is the factor times the squared
norm. -/
theorem inner_smul_self_right {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x : E) (c : 𝕜) : ⟪x, c • x⟫_𝕜 = ‖x‖ ^ 2 • c := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.real_smul_eq_coe_mul, mul_comm]
  simp

/-- The expansion of `‖x + y‖⁴` in a real inner product space. The last two terms are the ones of
odd degree in each of the vectors. -/
theorem norm_add_pow_four_real {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x + y‖ ^ 4 = ‖x‖ ^ 4 + ‖y‖ ^ 4 + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) + 4 * ⟪x, y⟫ ^ 2 +
      4 * (‖x‖ ^ 2 * ⟪x, y⟫) + 4 * (‖y‖ ^ 2 * ⟪x, y⟫) := by
  calc ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 := by ring
    _ = (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2) ^ 2 := by rw [norm_add_sq_real]
    _ = _ := by ring

end EpsilonEridani
