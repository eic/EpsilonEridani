/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import EpsilonEridani.Mathematics.MeasureTheory.Measure.Decomposition.RadonNikodymExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.WithDensity.Normalization
import TauCeti.Probability.ConditionalProbability

/-!
# Extensions to `Mathlib.Probability.ConditionalProbability`

* `MeasureTheory.MemLp.cond`: functions in `Lᵖ` of a measure are in `Lᵖ` of its conditionings.
* `EpsilonEridani.cond_smul`: conditioning does not see a finite nonzero scalar factor.
* `EpsilonEridani.withDensity_ofReal_realDensityOn_div_eq_cond`: the normalized density of a
  conditioning, when it is absolutely continuous.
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

/-- For a finite restriction, the restriction and the conditioned measure have the same
absolute continuity properties. -/
theorem cond_absolutelyContinuous_iff_restrict {ν μ : Measure Ω} {s : Set Ω}
    [IsFiniteMeasure (ν.restrict s)] : cond ν s ≪ μ ↔ ν.restrict s ≪ μ := by
  rw [← cond_univ_restrict]
  exact ⟨absolutelyContinuous_cond_univ.trans, cond_absolutelyContinuous.trans⟩

/-- An absolutely continuous conditioning on a measurable set is represented by the real
density of the restriction divided by the real value of the mass. Both sides are zero
when that mass is zero or infinite. -/
theorem withDensity_ofReal_realDensityOn_div_eq_cond {ν μ : Measure Ω} [SigmaFinite μ]
    {s : Set Ω} (hs : MeasurableSet s) (hac : cond ν s ≪ μ) :
    (μ.withDensity fun x => ENNReal.ofReal (ν.realDensityOn μ s x / (ν s).toReal)) =
      cond ν s := by
  rcases eq_or_ne (ν s) 0 with h0 | h0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    simp [h0]
  rw [withDensity_ofReal_div_eq_inv_smul h0, ProbabilityTheory.cond]
  rcases eq_or_ne (ν s) ∞ with ht | ht
  · simp [ht]
  have : IsFiniteMeasure (ν.restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ, lt_top_iff_ne_top] using ht⟩
  rw [Measure.withDensity_ofReal_realDensityOn hs.nullMeasurableSet (Measure.rnDeriv_lt_top _ _)
    (cond_absolutelyContinuous_iff_restrict.1 hac)]

/-- The density of a restriction divided by the real value of its mass is integrable.
This includes the zero density at zero or infinite mass. -/
theorem integrable_realDensityOn_div_measureReal {ν μ : Measure Ω} {s : Set Ω}
    (hs : NullMeasurableSet s μ) :
    Integrable (fun x => ν.realDensityOn μ s x / (ν s).toReal) μ := by
  rcases eq_or_ne (ν s) ∞ with ht | ht
  · simp [ht]
  exact (Measure.integrable_realDensityOn (μ := μ) ν hs ht).div_const _

end EpsilonEridani
