/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Measures with a density

A density `g` against `μ` defines a probability measure `μ.withDensity g` exactly when its lower
integral is `1` (`isProbabilityMeasure_withDensity_iff`). Mathlib has the finite-measure version
(`MeasureTheory.isFiniteMeasure_withDensity`) but not the normalised one.

The signed measure `μ.withDensityᵥ f` of a non-integrable `f` is `0`
(`withDensityᵥ_eq_zero_of_not_integrable`); Mathlib states this only through the definition.

`exists_integrable_exp_mul_abs_of_subset_Icc` supplies the exponential moment hypothesis
for polynomial bases on bounded real intervals with constant weight `1`.

For an absolutely continuous, σ-finite measure concentrated on `[1, ∞)`, the reciprocal
pushforward has a density on `(0, 1]` given by the reciprocal change of variables, using
TauCeti's `map_withDensity_abs_deriv_mul`.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For an absolutely continuous, σ-finite measure concentrated on `[1, ∞)`, the reciprocal
pushforward's density on `(0, 1]` is the original density evaluated at the reciprocal
and weighted by the inverse square. -/
theorem map_inv_eq_withDensity_of_ae_one_le {ν : Measure ℝ} [SigmaFinite ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  have himage : (fun z : ℝ => z⁻¹) '' Ioc 0 1 = Ici 1 := by
    ext ω
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact one_le_inv_iff₀.mpr hz
    · intro hω
      exact ⟨ω⁻¹, one_le_inv_iff₀.mp (by simpa using hω : 1 ≤ (ω⁻¹)⁻¹), inv_inv ω⟩
  have hrestrict : (volume.restrict (Ici (1 : ℝ))).withDensity (ν.rnDeriv volume) = ν := by
    rw [← restrict_withDensity measurableSet_Ici, Measure.withDensity_rnDeriv_eq _ _ hac]
    exact Measure.restrict_eq_self_of_ae_mem hν
  -- Push the proposed density back to the original measure, then invert again.
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := ν.rnDeriv volume) measurableSet_Ioc
    (fun z (hz : z ∈ Ioc (0 : ℝ) 1) => (hasDerivAt_inv hz.1.ne').hasDerivWithinAt)
    (fun _ _ _ _ h => inv_injective h)
  rw [himage, hrestrict] at hmap
  simpa only [Measure.map_map measurable_inv measurable_inv, inv_involutive.comp_self,
    Measure.map_id, abs_neg, abs_inv, abs_sq] using
    (congrArg (Measure.map (fun z : ℝ => z⁻¹)) hmap).symm

/-- Inversion sends an absolutely continuous σ-finite measure on `[1, ∞)` to a measure
absolutely continuous with respect to Lebesgue measure on `(0, 1]`. -/
theorem map_inv_absolutelyContinuous_of_ae_one_le {ν : Measure ℝ} [SigmaFinite ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [map_inv_eq_withDensity_of_ae_one_le hac hν]
  exact withDensity_absolutelyContinuous _ _

/-- A density defines a probability measure exactly when its lower integral is `1`. -/
theorem isProbabilityMeasure_withDensity_iff {g : α → ℝ≥0∞} :
    IsProbabilityMeasure (μ.withDensity g) ↔ ∫⁻ x, g x ∂μ = 1 := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The signed measure with a non-integrable density is `0`. -/
theorem withDensityᵥ_eq_zero_of_not_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → E} (hf : ¬Integrable f μ) : μ.withDensityᵥ f = 0 := by
  -- `Measure.withDensityᵥ` is a `dite` on integrability whose `else` branch is `0`.
  rw [Measure.withDensityᵥ]
  exact dite_eq_right hf

/-- Lebesgue measure restricted to a subset of a bounded interval, with constant density `1`,
has a finite exponential moment. -/
theorem exists_integrable_exp_mul_abs_of_subset_Icc {s : Set ℝ} {a b : ℝ} (hs : s ⊆ Set.Icc a b) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|))
      ((volume.restrict s).withDensity fun _ => ENNReal.ofReal 1) := by
  refine ⟨1, one_pos, ?_⟩
  rw [ENNReal.ofReal_one, ← Pi.one_def, withDensity_one]
  exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (1 * |x|)).integrableOn_Icc).mono_set hs

end EpsilonEridani
