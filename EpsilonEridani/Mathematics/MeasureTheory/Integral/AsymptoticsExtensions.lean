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
(`MeasureTheory.LocallyIntegrable.integrable_of_integrable_norm_pow_smul`). This complements
Mathlib's `MeasureTheory.LocallyIntegrable.integrable_of_isBigO_cocompact`: on the closed unit ball
local integrability suffices, and outside it `‖f x‖ ≤ ‖x‖ ^ k * ‖f x‖`.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [SeminormedAddCommGroup α] [ProperSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E}

/-- A locally integrable function whose `k`-th norm moment `x ↦ ‖x‖ ^ k • f x` is integrable is
integrable. -/
theorem LocallyIntegrable.integrable_of_integrable_norm_pow_smul (hf : LocallyIntegrable f μ)
    (k : ℕ) (hmom : Integrable (fun x => ‖x‖ ^ k • f x) μ) : Integrable f μ := by
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : α) 1)]
  -- Local integrability on the closed unit ball; outside it `‖f x‖ ≤ ‖x‖ ^ k * ‖f x‖`.
  refine (hf.integrableOn_isCompact (isCompact_closedBall _ _)).union
    (Integrable.mono hmom.integrableOn hf.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun x hx => ?_))
  have hx : 1 ≤ ‖x‖ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  rw [norm_smul, norm_pow, norm_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hx)

end MeasureTheory
