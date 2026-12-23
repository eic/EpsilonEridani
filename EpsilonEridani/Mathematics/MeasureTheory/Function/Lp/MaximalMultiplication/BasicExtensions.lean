/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Basic

/-!
# Bounded rescaling of maximal multiplication operators

The graph of a maximal multiplication operator can be described by an equation between
bounded multiplication operators whenever the symbol admits an almost everywhere nonzero
bounded rescaling. For a real or complex symbol `a`, the reciprocal of `1 + ‖a‖` provides
such a rescaling.
-/

public section

open MeasureTheory MeasureTheory.Lp Filter
open scoped ENNReal

namespace EpsilonEridani

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}

section NormedField

variable {E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An almost everywhere nonzero rescaling converts the graph condition for a maximal
multiplication operator into an equation between bounded multiplication operators. -/
theorem mem_graph_maximalMultiplication_iff_multiplicationOperator
    {a d : α → 𝕜} {u v : Lp 𝕜 ∞ μ} (hd : ∀ᵐ t ∂μ, d t ≠ 0)
    (hu : u =ᵐ[μ] d) (hv : v =ᵐ[μ] fun t ↦ d t * a t) (x y : Lp E p μ) :
    (x, y) ∈ (maximalMultiplication (E := E) p μ a).graph ↔
      multiplicationOperator u y = multiplicationOperator v x := by
  rw [mem_graph_maximalMultiplication_iff, Lp.ext_iff]
  apply eventually_congr
  filter_upwards [multiplicationOperator_ae u y, multiplicationOperator_ae v x,
    hu, hv, hd] with t hy hx hut hvt hdt
  rw [hy, hx, hut, hvt, ← smul_smul, smul_right_inj hdt]

end NormedField

variable [RCLike 𝕜] {a : α → 𝕜}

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

end EpsilonEridani
