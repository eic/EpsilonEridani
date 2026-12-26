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
import TauCeti.MeasureTheory.Integral.Dilation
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

The reciprocal pushforward of an absolutely continuous, σ-finite real measure has a density
given by the reciprocal change of variables, using TauCeti's `map_withDensity_abs_deriv_mul`.
For a measure concentrated on `[1, ∞)`, the formula restricts to `(0, 1]`.

The pushforward of a density `d (y, a)` on `ℝ × α` under a fibrewise rescaling `(y, a) ↦ c a * y`
is again given by a density, `map_mul_withDensity_prod`. This is the multiplicative convolution that
relates a density in a momentum fraction to a density in a fraction of that fraction.

`realDensityOn ν μ s` is the real-valued density with respect to `μ` of the absolutely continuous
part of `ν` on the set `s`, extended by zero. When `ν` is absolutely continuous on `s` it recovers
the restriction of `ν` to `s` (`withDensity_ofReal_realDensityOn`).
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

/-- For an absolutely continuous, σ-finite measure concentrated on `[1, ∞)`, the reciprocal
pushforward has the reciprocal change-of-variables density on `(0, 1]`. -/
theorem map_inv_eq_withDensity_of_ae_one_le {ν : Measure ℝ} [SigmaFinite ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  have hmem : ∀ᵐ z ∂ν.map (fun ω : ℝ => ω⁻¹), z ∈ Ioc (0 : ℝ) 1 :=
    (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioc).mpr <|
      hν.mono fun ω hω => one_le_inv_iff₀.mp (by simpa using hω : 1 ≤ (ω⁻¹)⁻¹)
  rw [← restrict_withDensity measurableSet_Ioc, ← map_inv_eq_withDensity hac,
    Measure.restrict_eq_self_of_ae_mem hmem]

/-- Inversion sends an absolutely continuous σ-finite measure on `[1, ∞)` to a measure
absolutely continuous with respect to Lebesgue measure on `(0, 1]`. -/
theorem map_inv_absolutelyContinuous_of_ae_one_le {ν : Measure ℝ} [SigmaFinite ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [map_inv_eq_withDensity_of_ae_one_le hac hν]
  exact withDensity_absolutelyContinuous _ _

/-- The pushforward of a measure with density `d` on `ℝ × α` under the fibrewise rescaling
`(y, a) ↦ c a * y`, with `c a ≠ 0` almost everywhere, has the density
`x ↦ ∫⁻ a, |(c a)⁻¹| d (x / c a, a)`. -/
theorem map_mul_withDensity_prod [SFinite μ] {c : α → ℝ} (hc : Measurable c)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) {d : ℝ × α → ℝ≥0∞} (hd : Measurable d) :
    ((volume.prod μ).withDensity d).map (fun p => c p.2 * p.1) =
      volume.withDensity (fun x => ∫⁻ a, ENNReal.ofReal |(c a)⁻¹| * d (x / c a, a) ∂μ) := by
  have hm : Measurable fun p : ℝ × α => c p.2 * p.1 := by fun_prop
  ext B hB
  let F : ℝ → α → ℝ≥0∞ := fun x a => B.indicator (fun _ => ENNReal.ofReal |(c a)⁻¹| *
    d (x / c a, a)) x
  have hF : Measurable (Function.uncurry F) :=
    Measurable.indicator (f := fun p : ℝ × α => ENNReal.ofReal |(c p.2)⁻¹| * d (p.1 / c p.2, p.2))
      (s := Prod.fst ⁻¹' B) (by fun_prop) (measurable_fst hB)
  -- On each fibre, substitute `x = c a * y`.
  have hfibre : ∀ᵐ a ∂μ, ∫⁻ y, ((fun p : ℝ × α => c p.2 * p.1) ⁻¹' B).indicator d (y, a) =
      ∫⁻ x, F x a := by
    filter_upwards [hc0] with a ha
    calc
      _ = ∫⁻ y, B.indicator (fun x => d (x / c a, a)) (c a * y) :=
        lintegral_congr fun y => by
          by_cases hy : c a * y ∈ B <;> simp [hy, mul_div_cancel_left₀ _ ha]
      _ = ENNReal.ofReal |(c a)⁻¹| * ∫⁻ x, B.indicator (fun x => d (x / c a, a)) x := by
        simpa only [add_zero] using
          Measure.lintegral_comp_mul_add volume (B.indicator fun x => d (x / c a, a)) ha 0
      _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x => by simp [F, indicator]
  rw [Measure.map_apply hm hB, withDensity_apply _ (hm hB), withDensity_apply _ hB,
    ← lintegral_indicator (hm hB), lintegral_prod_symm' _ (hd.indicator (hm hB)),
    lintegral_congr_ae hfibre,
    lintegral_lintegral_swap (f := fun a x => F x a) (hF.comp measurable_swap).aemeasurable,
    ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B <;> simp [F, hx]

/-- The restriction to a null-measurable set of a measure with a density is the restricted measure
with the same density. Mathlib has this for measurable sets. -/
theorem restrict_withDensity₀ {s : Set α} (hs : NullMeasurableSet s μ) (f : α → ℝ≥0∞) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  have h := hs.toMeasurable_ae_eq
  rw [← Measure.restrict_congr_set h,
    ← Measure.restrict_congr_set (withDensity_absolutelyContinuous μ f h),
    restrict_withDensity (measurableSet_toMeasurable μ s)]

/-- The real-valued density with respect to `μ` of the absolutely continuous part of `ν` on the set
`s`, extended by zero outside `s`. -/
noncomputable def realDensityOn (ν μ : Measure α) (s : Set α) : α → ℝ :=
  s.indicator fun x => ((ν.restrict s).rnDeriv μ x).toReal

theorem realDensityOn_def (ν μ : Measure α) (s : Set α) :
    realDensityOn ν μ s = s.indicator fun x => ((ν.restrict s).rnDeriv μ x).toReal := (rfl)

@[simp]
theorem realDensityOn_of_notMem (ν μ : Measure α) {s : Set α} {x : α} (hx : x ∉ s) :
    realDensityOn ν μ s x = 0 := by
  rw [realDensityOn_def, indicator_of_notMem hx]

theorem realDensityOn_nonneg (ν μ : Measure α) (s : Set α) (x : α) : 0 ≤ realDensityOn ν μ s x := by
  rw [realDensityOn_def]
  exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x

@[fun_prop]
theorem measurable_realDensityOn (ν μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    Measurable (realDensityOn ν μ s) := by
  rw [realDensityOn_def]
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.indicator hs

/-- A σ-finite measure restricted to a set `s`, absolutely continuous with respect to `μ`, has the
density `realDensityOn ν μ s`. -/
theorem withDensity_ofReal_realDensityOn {ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite μ] [SigmaFinite (ν.restrict s)] (hac : ν.restrict s ≪ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) = ν.restrict s := by
  have h : (fun x => ENNReal.ofReal (realDensityOn ν μ s x)) =ᵐ[μ]
      s.indicator ((ν.restrict s).rnDeriv μ) := by
    filter_upwards [(ν.restrict s).rnDeriv_lt_top μ] with x hx
    by_cases hxs : x ∈ s <;> simp [realDensityOn_def, hxs, hx.ne]
  rw [withDensity_congr_ae h, withDensity_indicator hs, ← restrict_withDensity hs,
    Measure.withDensity_rnDeriv_eq _ _ hac, Measure.restrict_restrict hs, inter_self]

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
