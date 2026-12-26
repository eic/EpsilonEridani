/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extensions to `Mathlib.Probability.ConditionalProbability`

* `ProbabilityTheory.cond_univ_eq_inv_smul`: conditioning on the whole space normalises a measure.
* `ProbabilityTheory.integral_cond_univ`, `MeasureTheory.MemLp.cond_univ`: integrals against the
  normalised measure, and functions in `Lᵖ` of it.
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

/-- The integral against a measure normalised by its total mass. -/
theorem integral_cond_univ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : Measure Ω)
    (f : Ω → G) : ∫ x, f x ∂cond μ univ = (μ univ).toReal⁻¹ • ∫ x, f x ∂μ := by
  rw [cond_univ_eq_inv_smul, integral_smul_measure, ENNReal.toReal_inv]

/-- A function in `Lᵖ` of a measure is in `Lᵖ` of the measure normalised by its total mass. -/
theorem _root_.MeasureTheory.MemLp.cond_univ {G : Type*} [NormedAddCommGroup G] {μ : Measure Ω}
    {f : Ω → G} {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp f p (cond μ univ) := by
  rw [cond_univ_eq_inv_smul]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  exact hf.smul_measure (ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 hμ))

/-- Conditioning a measure on a set is unchanged when the measure is multiplied by a finite nonzero
constant. -/
theorem cond_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (μ : Measure Ω) (s : Set Ω) :
    cond (c • μ) s = cond μ s := by
  rw [cond, cond, Measure.restrict_smul, _root_.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (.inl hc0) (.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc, one_mul]

end ProbabilityTheory
