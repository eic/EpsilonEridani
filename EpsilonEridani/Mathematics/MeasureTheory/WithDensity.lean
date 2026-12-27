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

A measure is σ-finite when it becomes σ-finite after weighting by a density that is nonzero almost
everywhere (`sigmaFinite_of_sigmaFinite_withDensity`). This is a converse of Mathlib's
`MeasureTheory.SigmaFinite.withDensity_of_ne_top`.

The signed measure `μ.withDensityᵥ f` of a non-integrable `f` is `0`
(`withDensityᵥ_eq_zero_of_not_integrable`); Mathlib states this only through the definition.

`exists_integrable_exp_mul_abs_of_subset_Icc` supplies the exponential moment hypothesis
for polynomial bases on bounded real intervals with constant weight `1`.

The reciprocal pushforward of an absolutely continuous, σ-finite real measure has a density
given by the reciprocal change of variables, using TauCeti's `map_withDensity_abs_deriv_mul`.
`EpsilonEridani.Mathematics.MeasureTheory.Measure.AbsolutelyContinuous.map_inv` gives
absolute continuity of the reciprocal pushforward with respect to Lebesgue measure.
With `open EpsilonEridani.Mathematics`, it is available as `hac.map_inv` for `hac : ν ≪ volume`.
For a measure concentrated on `[1, ∞)`, the formula restricts to `(0, 1]`.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The reciprocal pushforward of an absolutely continuous, σ-finite real measure has density
given by evaluating the original density at the reciprocal and weighting by the inverse square. -/
theorem map_inv_eq_withDensity {ν : Measure ℝ} [SigmaFinite ν] (hac : ν ≪ volume) :
    ν.map (fun ω : ℝ => ω⁻¹) = volume.withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  have himage : (fun z : ℝ => z⁻¹) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
    rw [inv_involutive.image_eq_preimage_symm]
    ext z
    simp
  -- Push the proposed density back to the original measure, then invert again.
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := ν.rnDeriv volume) (measurableSet_singleton (0 : ℝ)).compl
    (fun z hz => (hasDerivAt_inv (by simpa using hz : z ≠ 0)).hasDerivWithinAt)
    inv_injective.injOn
  rw [himage, restrict_compl_singleton, Measure.withDensity_rnDeriv_eq _ _ hac] at hmap
  simpa only [Measure.map_map measurable_inv measurable_inv, inv_involutive.comp_self,
    Measure.map_id, abs_neg, abs_inv, abs_sq] using
    (congrArg (Measure.map (fun z : ℝ => z⁻¹)) hmap).symm

/-- Inversion preserves absolute continuity with respect to Lebesgue measure. -/
protected theorem Mathematics.MeasureTheory.Measure.AbsolutelyContinuous.map_inv
    {ν : Measure ℝ} (hac : ν ≪ volume) :
    ν.map (fun ω : ℝ => ω⁻¹) ≪ volume := by
  refine (hac.map measurable_inv).trans ?_
  rw [map_inv_eq_withDensity (ν := volume) Measure.AbsolutelyContinuous.rfl]
  exact withDensity_absolutelyContinuous _ _

/-- The reciprocal pushforward of a measure concentrated on `[1, ∞)` lies almost everywhere
in `(0, 1]`. -/
theorem ae_mem_Ioc_map_inv_of_ae_one_le {ν : Measure ℝ}
    (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ∀ᵐ z ∂ν.map (fun ω : ℝ => ω⁻¹), z ∈ Ioc (0 : ℝ) 1 :=
  (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioc).mpr <|
    hν.mono fun ω hω => one_le_inv_iff₀.mp (by simpa using hω : 1 ≤ (ω⁻¹)⁻¹)

/-- For an absolutely continuous, σ-finite measure concentrated on `[1, ∞)`, the reciprocal
pushforward has the reciprocal change-of-variables density on `(0, 1]`. -/
theorem map_inv_eq_withDensity_of_ae_one_le {ν : Measure ℝ} [SigmaFinite ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  rw [← restrict_withDensity measurableSet_Ioc, ← map_inv_eq_withDensity hac,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_one_le hν)]

/-- Inversion sends an absolutely continuous measure on `[1, ∞)` to a measure
absolutely continuous with respect to Lebesgue measure on `(0, 1]`. -/
theorem map_inv_absolutelyContinuous_of_ae_one_le {ν : Measure ℝ}
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  have h := (Mathematics.MeasureTheory.Measure.AbsolutelyContinuous.map_inv hac).restrict
    (Ioc (0 : ℝ) 1)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_one_le hν)] at h

/-- A density defines a probability measure exactly when its lower integral is `1`. -/
theorem isProbabilityMeasure_withDensity_iff {g : α → ℝ≥0∞} :
    IsProbabilityMeasure (μ.withDensity g) ↔ ∫⁻ x, g x ∂μ = 1 := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- A measure is σ-finite if weighting it by a density that is nonzero almost everywhere gives a
σ-finite measure. -/
theorem sigmaFinite_of_sigmaFinite_withDensity {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) [SigmaFinite (μ.withDensity w)] : SigmaFinite μ := by
  have hwtop : ∀ᵐ x ∂μ, w x ≠ ∞ :=
    ae_of_forall_lintegral_ne_top_ae_restrict (w := w) fun _ _ hs =>
      (ae_lt_top' hw.restrict hs).mono fun _ hx => hx.ne
  rw [← withDensity_inv_same₀ hw hw0 hwtop]
  exact SigmaFinite.withDensity_of_ne_top
    ((withDensity_absolutelyContinuous _ _).ae_le (hw0.mono fun _ hx => ENNReal.inv_ne_top.2 hx))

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
