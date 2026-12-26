/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Extensions to `Mathlib.Probability.ConditionalProbability`

* `MeasureTheory.MemLp.cond`: functions in `Lᵖ` of a measure are in `Lᵖ` of its conditionings.
* `EpsilonEridani.cond_smul`: conditioning does not see a finite nonzero scalar factor.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A function in `Lᵖ` of a measure is in `Lᵖ` of the measure conditioned on any set. The set need
not be measurable, and its measure may be zero or infinite, in which case the conditioned measure
is zero. -/
theorem MeasureTheory.MemLp.cond {ε : Type*} [TopologicalSpace ε] [ENorm ε] {μ : Measure Ω}
    {f : Ω → ε} {p : ℝ≥0∞} (hf : MemLp f p μ) (s : Set Ω) :
    MemLp f p (ProbabilityTheory.cond μ s) := by
  rcases eq_or_ne (μ s) 0 with hs | hs
  · simp [cond_eq_zero_of_meas_eq_zero hs]
  · exact (hf.restrict s).smul_measure (ENNReal.inv_ne_top.2 hs)

namespace EpsilonEridani

/-- Conditioning a measure on a set is unchanged when the measure is multiplied by a finite nonzero
constant. -/
@[simp]
theorem cond_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (μ : Measure Ω) (s : Set Ω) :
    cond (c • μ) s = cond μ s := by
  have hcancel : (c * μ s)⁻¹ * c = (μ s)⁻¹ := by
    rw [ENNReal.mul_inv (.inl hc0) (.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc,
      one_mul]
  simp [ProbabilityTheory.cond, smul_smul, hcancel]

end EpsilonEridani
