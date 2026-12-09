/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Shifts of positive operators by a positive scalar

`Mathlib.Analysis.InnerProductSpace.Positive` defines positive operators on an inner product
space and proves `isUnit_of_forall_le_norm_inner_map`: an operator whose quadratic form is bounded
below by a positive multiple of `‖x‖²` is invertible on a Hilbert space. This file applies it to
the shift `T + μ` of a positive operator `T` by a real `μ > 0`, whose quadratic form is at least
`μ ‖x‖²`. Such shifts are the operators inverted in Tikhonov regularisation, where `T = R† R`.

## Main statements

* `ContinuousLinearMap.IsPositive.mul_norm_le_norm_add_smul_one_apply`: `μ ‖x‖ ≤ ‖(T + μ) x‖`.
* `ContinuousLinearMap.IsPositive.isUnit_add_smul_one`: `T + μ` is invertible for `μ > 0`.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T : E →L[𝕜] E}

/-- The quadratic form of the shift `T + μ` of a positive operator is at least `μ ‖x‖²`. -/
theorem IsPositive.mul_norm_sq_le_re_inner_add_smul_one_apply (hT : T.IsPositive) (μ : ℝ)
    (x : E) : μ * ‖x‖ ^ 2 ≤ re ⟪(T + (μ : 𝕜) • 1) x, x⟫_𝕜 := by
  have := hT.re_inner_nonneg_left x
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
    conj_ofReal, map_add, re_ofReal_mul, inner_self_eq_norm_sq]
  linarith

/-- The shift `T + μ` of a positive operator is bounded below by `μ`. For `μ ≤ 0` the statement
is trivial. -/
theorem IsPositive.mul_norm_le_norm_add_smul_one_apply (hT : T.IsPositive) (μ : ℝ) (x : E) :
    μ * ‖x‖ ≤ ‖(T + (μ : 𝕜) • 1) x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ hx
  calc μ * ‖x‖ * ‖x‖ = μ * ‖x‖ ^ 2 := by ring
    _ ≤ re ⟪(T + (μ : 𝕜) • 1) x, x⟫_𝕜 := hT.mul_norm_sq_le_re_inner_add_smul_one_apply μ x
    _ ≤ ‖(T + (μ : 𝕜) • 1) x‖ * ‖x‖ := (re_le_norm _).trans (norm_inner_le_norm _ _)

/-- On a Hilbert space, the shift `T + μ` of a positive operator by `μ > 0` is invertible. -/
theorem IsPositive.isUnit_add_smul_one [CompleteSpace E] (hT : T.IsPositive) {μ : ℝ}
    (hμ : 0 < μ) : IsUnit (T + (μ : 𝕜) • 1) :=
  isUnit_of_forall_le_norm_inner_map _ (c := ⟨μ, hμ.le⟩) hμ fun x =>
    calc ‖x‖ ^ 2 * μ = μ * ‖x‖ ^ 2 := mul_comm _ _
      _ ≤ re ⟪(T + (μ : 𝕜) • 1) x, x⟫_𝕜 := hT.mul_norm_sq_le_re_inner_add_smul_one_apply μ x
      _ ≤ ‖⟪(T + (μ : 𝕜) • 1) x, x⟫_𝕜‖ := re_le_norm _

end ContinuousLinearMap
