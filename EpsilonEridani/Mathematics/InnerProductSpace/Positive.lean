/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Shifts of positive operators by a positive scalar

`Mathlib.Analysis.InnerProductSpace.Positive` defines positive operators on an inner product
space, and TauCeti's `isUnit_of_coercive` and `mul_norm_le_norm_apply_of_coercive` show that an
operator whose quadratic form is bounded below by a positive multiple of `‖x‖²` is bounded below
and invertible on a Hilbert space. This file applies them to the shift `T + μ` of a positive
operator `T` by a real `μ > 0`, whose quadratic form is at least `μ ‖x‖²`. Such shifts are the
operators inverted in Tikhonov regularisation, where `T = R† R`.

## Main statements

* `ContinuousLinearMap.IsPositive.mul_norm_le_norm_add_smul_one_apply`: `μ ‖x‖ ≤ ‖(T + μ) x‖`.
* `ContinuousLinearMap.IsPositive.isUnit_add_smul_one`: `T + μ` is invertible for `μ > 0`.
* `ContinuousLinearMap.IsPositive.norm_ringInverse_add_smul_one_le`: `‖(T + μ)⁻¹‖ ≤ μ⁻¹` for
  `μ > 0`.
* `ContinuousLinearMap.IsPositive.norm_ringInverse_add_smul_one_apply_apply_le`:
  `‖(T + μ)⁻¹ (T x)‖ ≤ ‖x‖` for `μ > 0`.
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
    μ * ‖x‖ ≤ ‖(T + (μ : 𝕜) • 1) x‖ :=
  mul_norm_le_norm_apply_of_coercive _ (hT.mul_norm_sq_le_re_inner_add_smul_one_apply μ) x

/-- On a Hilbert space, the shift `T + μ` of a positive operator by `μ > 0` is invertible. -/
theorem IsPositive.isUnit_add_smul_one [CompleteSpace E] (hT : T.IsPositive) {μ : ℝ}
    (hμ : 0 < μ) : IsUnit (T + (μ : 𝕜) • 1) :=
  isUnit_of_coercive _ hμ (hT.mul_norm_sq_le_re_inner_add_smul_one_apply μ)

/-- The inverse of the shift `T + μ` of a positive operator by `μ > 0` has norm at most `μ⁻¹`. -/
theorem IsPositive.norm_ringInverse_add_smul_one_le (hT : T.IsPositive) {μ : ℝ} (hμ : 0 < μ) :
    ‖Ring.inverse (T + (μ : 𝕜) • 1)‖ ≤ μ⁻¹ :=
  norm_ringInverse_le_of_forall_norm_le (inv_nonneg.2 hμ.le) fun x => by
    rw [inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]
    exact hT.mul_norm_le_norm_add_smul_one_apply μ x

/-- For a positive operator `T` and `μ > 0`, `‖(T + μ)⁻¹ (T x)‖ ≤ ‖x‖`. -/
theorem IsPositive.norm_ringInverse_add_smul_one_apply_apply_le [CompleteSpace E]
    (hT : T.IsPositive) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ‖Ring.inverse (T + (μ : 𝕜) • 1) (T x)‖ ≤ ‖x‖ := by
  -- `u = (T + μ)⁻¹ (T x)` solves `T u + μ u = T x`, so `T (x - u) = μ u`
  have hu := apply_ringInverse_apply (hT.isUnit_add_smul_one hμ) (T x)
  generalize Ring.inverse (T + (μ : 𝕜) • 1) (T x) = u at hu ⊢
  rw [add_apply, smul_apply, one_apply_eq_self] at hu
  have hTu : T (x - u) = (μ : 𝕜) • u := by rw [map_sub, ← hu, add_sub_cancel_left]
  -- positivity of `T` at `x - u` gives `μ (re ⟪u, x⟫ - ‖u‖²) ≥ 0`, so `‖u‖² ≤ ‖u‖ ‖x‖`
  have hpos := hT.re_inner_nonneg_left (x - u)
  rw [hTu, inner_smul_left, conj_ofReal, re_ofReal_mul, inner_sub_right, map_sub,
    @inner_self_eq_norm_sq 𝕜] at hpos
  have hle : ‖u‖ ^ 2 ≤ ‖u‖ * ‖x‖ :=
    (sub_nonneg.1 (nonneg_of_mul_nonneg_right hpos hμ)).trans
      ((re_le_norm _).trans (norm_inner_le_norm u x))
  nlinarith [norm_nonneg x]

end ContinuousLinearMap
