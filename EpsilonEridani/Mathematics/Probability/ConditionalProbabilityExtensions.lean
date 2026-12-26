/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Probability.ConditionalProbability

/-!
# Extensions to `Mathlib.Probability.ConditionalProbability`

* `ProbabilityTheory.cond_univ_eq_inv_smul`: conditioning on the whole space normalises a measure.
* `ProbabilityTheory.cond_smul`: conditioning does not see a finite nonzero scalar factor.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- Conditioning a measure on the whole space divides it by its total mass. -/
theorem cond_univ_eq_inv_smul (μ : Measure Ω) : cond μ univ = (μ univ)⁻¹ • μ := by
  rw [cond, Measure.restrict_univ]

/-- Conditioning a measure on a set is unchanged when the measure is multiplied by a finite nonzero
constant. -/
theorem cond_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (μ : Measure Ω) (s : Set Ω) :
    cond (c • μ) s = cond μ s := by
  rw [cond, cond, Measure.restrict_smul, _root_.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (.inl hc0) (.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc, one_mul]

end ProbabilityTheory
