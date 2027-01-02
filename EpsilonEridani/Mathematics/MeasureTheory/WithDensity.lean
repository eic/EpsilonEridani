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
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measures with a density

A density `g` against `μ` defines a probability measure `μ.withDensity g` exactly when its lower
integral is `1` (`isProbabilityMeasure_withDensity_iff`). Mathlib has the finite-measure version
(`MeasureTheory.isFiniteMeasure_withDensity`) but not the normalised one.

A measure is σ-finite when it becomes σ-finite after weighting by a density that is nonzero almost
everywhere (`sigmaFinite_of_sigmaFinite_withDensity`). This is a converse of Mathlib's
`MeasureTheory.SigmaFinite.withDensity_of_ne_top`. A σ-finite weighted measure also forces
its almost-everywhere measurable density to be finite almost everywhere
(`ae_ne_top_of_sigmaFinite_withDensity`).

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

Swapping a weighted product swaps the reference measures and the density's arguments
(`map_swap_withDensity_prod`). Integrating the joint density over the first coordinate gives
the second marginal density (`snd_withDensity_prod` and, with almost everywhere integrable
slices, `snd_withDensity_prod_ofReal`). Dividing a joint density by the mass of each slice
preserves measurability (`measurable_div_lintegral_slice`). Dividing a real density by a
nonzero total mass scales its measure by the inverse mass (`withDensity_ofReal_div_eq_inv_smul`).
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

/-- A density defines a probability measure exactly when its lower integral is `1`. -/
theorem isProbabilityMeasure_withDensity_iff {g : α → ℝ≥0∞} :
    IsProbabilityMeasure (μ.withDensity g) ↔ ∫⁻ x, g x ∂μ = 1 := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- If a measure weighted by an almost-everywhere measurable density is σ-finite, the
density is finite almost everywhere for the reference measure. -/
theorem ae_ne_top_of_sigmaFinite_withDensity {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    [SigmaFinite (μ.withDensity w)] : ∀ᵐ x ∂μ, w x ≠ ∞ :=
  ae_of_forall_lintegral_ne_top_ae_restrict (w := w) fun _ _ hs =>
    (ae_lt_top' hw.restrict hs).mono fun _ hx => hx.ne

/-- A measure is σ-finite if weighting it by a density that is nonzero almost everywhere gives a
σ-finite measure. -/
theorem sigmaFinite_of_sigmaFinite_withDensity {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) [SigmaFinite (μ.withDensity w)] : SigmaFinite μ := by
  rw [← withDensity_inv_same₀ hw hw0 (ae_ne_top_of_sigmaFinite_withDensity hw)]
  exact SigmaFinite.withDensity_of_ne_top
    ((withDensity_absolutelyContinuous _ _).ae_le (hw0.mono fun _ hx => ENNReal.inv_ne_top.2 hx))

/-- After swapping, the first marginal is σ-finite if the original second marginal is. -/
instance {β : Type*} [MeasurableSpace β] (ρ : Measure (α × β)) [SigmaFinite ρ.snd] :
    SigmaFinite (ρ.map Prod.swap).fst := by
  rw [Measure.fst_map_swap]
  infer_instance

/-- Swapping the coordinates of a weighted product of s-finite measures swaps the
reference measures and precomposes the density with `Prod.swap`. -/
theorem map_swap_withDensity_prod {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite μ] [SFinite ν] (f : α × β → ℝ≥0∞) :
    ((μ.prod ν).withDensity f).map Prod.swap = (ν.prod μ).withDensity (fun p => f p.swap) := by
  have h := (MeasurableEquiv.prodComm : α × β ≃ᵐ β × α).map_withDensity (μ.prod ν) f
  change ((μ.prod ν).withDensity f).map Prod.swap =
    ((μ.prod ν).map Prod.swap).withDensity (fun p => f p.swap) at h
  simpa only [Measure.prod_swap] using h

/-- Integrating a joint density in the first coordinate gives the density of its second marginal.
This is Tau Ceti's `Measure.fst_withDensity_prod` with the coordinates swapped. -/
theorem snd_withDensity_prod {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite μ] [SFinite ν] {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity (fun y => ∫⁻ x, f (x, y) ∂μ) := by
  rw [← Measure.fst_map_swap, map_swap_withDensity_prod]
  exact Measure.fst_withDensity_prod hf.prod_swap

/-- The second marginal of a nonnegative real density with integrable slices almost everywhere
has real density given by the slice integrals. -/
theorem snd_withDensity_prod_ofReal {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hf : AEMeasurable f (μ.prod ν))
    (h₀ : 0 ≤ᵐ[μ.prod ν] f) (hInt : ∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) :
    ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (f p))).snd =
      ν.withDensity (fun y => ENNReal.ofReal (∫ x, f (x, y) ∂μ)) := by
  rw [snd_withDensity_prod hf.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hInt, Measure.ae_ae_snd_of_ae_prod μ ν h₀] with y hy hy₀
  exact (ofReal_integral_eq_lintegral_ofReal hy hy₀).symm

/-- Dividing a real density by the real value of a nonzero mass scales its measure by the
inverse mass. For infinite mass, both measures are zero. -/
theorem withDensity_ofReal_div_eq_inv_smul {f : α → ℝ} {mass : ℝ≥0∞}
    (h₀ : mass ≠ 0) :
    (μ.withDensity fun x => ENNReal.ofReal (f x / mass.toReal)) =
      mass⁻¹ • (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  rcases eq_or_ne mass ∞ with rfl | ht
  · simp
  simp_rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h₀ ht), ENNReal.ofReal_toReal ht,
    ENNReal.div_eq_inv_mul]
  simpa only [Pi.smul_def, smul_eq_mul] using
    withDensity_smul' (μ := μ) mass⁻¹ (fun x => ENNReal.ofReal (f x)) (ENNReal.inv_ne_top.mpr h₀)

/-- A jointly measurable product density remains measurable after dividing by the mass of
each slice in the second coordinate against an s-finite reference measure. -/
theorem measurable_div_lintegral_slice {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : α × β => f p / ∫⁻ y, f (p.1, y) ∂ν) :=
  hf.div (hf.lintegral_prod_right'.comp measurable_fst)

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
