/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Essentially bounded rescalings

For an almost everywhere strongly measurable real or complex function `a`,
both the reciprocal of `1 + ‖a‖` and its product with `a` are essentially bounded.
These bounds allow multiplication equations with unbounded coefficients to be rescaled
to equations with bounded coefficients.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {a : α → 𝕜}

/-- The reciprocal of `1 + ‖a‖` is essentially bounded for an almost everywhere strongly
measurable real or complex symbol `a`. -/
theorem memLp_top_inv_one_add_norm (ha : AEStronglyMeasurable a μ) :
    MemLp (fun t ↦ ((1 + ‖a t‖ : ℝ) : 𝕜)⁻¹) ∞ μ := by
  refine memLp_top_inv_of_ae_le_norm (ε := 1) ?_ zero_lt_one ?_
  · exact RCLike.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add ha.norm)
  · exact ae_of_all _ fun t ↦ by
      rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (norm_nonneg _)

/-- Multiplication by the reciprocal of `1 + ‖a‖` makes an almost everywhere strongly
measurable real or complex symbol `a` essentially bounded. -/
theorem memLp_top_inv_one_add_norm_mul (ha : AEStronglyMeasurable a μ) :
    MemLp (fun t ↦ ((1 + ‖a t‖ : ℝ) : 𝕜)⁻¹ * a t) ∞ μ := by
  apply memLp_top_of_bound ((memLp_top_inv_one_add_norm ha).aestronglyMeasurable.fun_mul ha) 1
  exact ae_of_all _ fun t ↦ by
    simp only [norm_mul, norm_inv, RCLike.norm_ofReal]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + ‖a t‖), ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

end MeasureTheory
