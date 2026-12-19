/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Integrability from a norm moment

A locally integrable function `f` on a proper normed group whose `k`-th norm moment
`x ↦ ‖x‖ ^ k • f x` is integrable is itself integrable
(`MeasureTheory.LocallyIntegrable.integrable_of_integrable_norm_pow_smul`). It is the special case
of Mathlib's `MeasureTheory.LocallyIntegrable.integrable_of_isBigO_cocompact` with comparison
function the moment itself: outside the closed unit ball `‖f x‖ ≤ ‖x‖ ^ k * ‖f x‖`.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [SeminormedAddCommGroup α] [ProperSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E}

/-- A locally integrable function whose `k`-th norm moment `x ↦ ‖x‖ ^ k • f x` is integrable is
integrable. -/
theorem LocallyIntegrable.integrable_of_integrable_norm_pow_smul (hf : LocallyIntegrable f μ)
    (k : ℕ) (hmom : Integrable (fun x => ‖x‖ ^ k • f x) μ) : Integrable f μ := by
  refine hf.integrable_of_isBigO_cocompact (Asymptotics.IsBigO.of_bound 1 ?_)
    (hmom.integrableAtFilter _)
  -- Outside the closed unit ball `‖f x‖ ≤ ‖x‖ ^ k * ‖f x‖`.
  filter_upwards [(isCompact_closedBall (0 : α) 1).compl_mem_cocompact] with x hx
  have hx : 1 ≤ ‖x‖ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  rw [one_mul, norm_smul, norm_pow, norm_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hx)

end MeasureTheory
