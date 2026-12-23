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
bounded rescaling whose product with the symbol is also essentially bounded.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

namespace Lp

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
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

end Lp

end MeasureTheory
