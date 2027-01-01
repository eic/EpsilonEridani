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
import TauCeti.MeasureTheory.Measure.Prod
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
For a measure concentrated on `[1, ∞)`, the formula restricts to `(0, 1]`.

The pushforward of a density `d (y, a)` on `ℝ × α` under a fibrewise rescaling `(y, a) ↦ c a * y`
is again given by a density, `map_mul_withDensity_prod`. This is the multiplicative convolution that
relates a density in a momentum fraction to a density in a fraction of that fraction.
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

/-- A family that changes the first coordinate of a product is quasi-measure-preserving if
it is jointly almost everywhere measurable and quasi-measure-preserving on almost every fibre. -/
theorem quasiMeasurePreserving_prod_fibrewise {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ρ] {f : β × α → γ}
    (hf : AEMeasurable f (ν.prod μ))
    (hfibre : ∀ᵐ a ∂μ, QuasiMeasurePreserving (fun b => f (b, a)) ν ρ) :
    QuasiMeasurePreserving (fun p : β × α => (f p, p.2)) (ν.prod μ) (ρ.prod μ) := by
  have hm := hf.prodMk measurable_snd.aemeasurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hs, ← compl_mem_ae_iff]
  have hsections := Measure.ae_ae_snd_of_ae_prod ρ μ
    (P := fun p => p ∈ sᶜ) (compl_mem_ae_iff.mpr hnull)
  have hmeas := hm.nullMeasurableSet_preimage hs.compl
  apply (Measure.ae_prod_iff_ae_ae₀ hmeas).2
  apply (Measure.ae_ae_comm₀ hmeas).2
  filter_upwards [hsections, hfibre] with a ha hfa
  exact hfa.ae ha

/-- The real first coordinate is nonzero almost everywhere for product volume. -/
theorem ae_fst_ne_zero_volume {β : Type*} [MeasureSpace β] :
    ∀ᵐ q : ℝ × β, q.1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)

/-- Dividing the real coordinate by an almost everywhere measurable and nonzero factor depending
on the second coordinate pulls back null sets of `volume.prod μ` to null sets. -/
theorem quasiMeasurePreserving_div_prod [SFinite μ] {c : α → ℝ} (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × α => (p.1 / c p.2, p.2)) (volume.prod μ)
      (volume.prod μ) := by
  refine quasiMeasurePreserving_prod_fibrewise
    (measurable_fst.aemeasurable.div (hc.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)) ?_
  filter_upwards [hc0] with a ha
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)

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
