/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Disintegration.Basic
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Prod.WithDensity
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Kernels from product densities

`normalizedSliceKernel` builds a finite kernel from a jointly measurable density and an
s-finite second reference measure. Slices with positive finite mass have mass one. Slices of
zero or infinite mass give the zero measure. Composing with an s-finite first marginal
recovers the joint measure when slice mass is finite almost everywhere for the first
reference measure. The fibres use Tau Ceti's `Measure.weighted`. The reconstruction
adapts the finite product-density formula in Tau Ceti's
`Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. With a σ-finite first marginal,
the normalized slices agree almost everywhere with Tau Ceti's `Measure.sigmaFiniteCondKernel`.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {w : α × β → ℝ≥0}

local notation "W" => fun p => (w p : ℝ≥0∞)
local notation "Z" => fun x => ∫⁻ y, W (x, y) ∂ν

/-- Normalize each slice of a jointly measurable density against a fixed s-finite
reference measure. Positive finite slices have mass one, while zero and infinite slices
give the zero measure. -/
noncomputable def normalizedSliceKernel (w : α × β → ℝ≥0) (ν : Measure β) [SFinite ν]
    (hw : Measurable w) : Kernel α β where
  toFun x := ν.weighted fun y => w (x, y)
  measurable' := Measure.measurable_weighted_const ν hw

/-- Each fibre is the reference measure weighted by the corresponding slice. -/
theorem normalizedSliceKernel_apply [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν hw x = ν.weighted (fun y => w (x, y)) := (rfl)

/-- The normalized slices have uniformly bounded total mass. -/
instance [SFinite ν] (hw : Measurable w) : IsFiniteKernel (normalizedSliceKernel w ν hw) := by
  refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
  rw [normalizedSliceKernel_apply]
  exact prob_le_one

/-- Normalizing a measurable real density on an almost everywhere nonnegative slice gives
the density divided by its Bochner integral. The resulting measure is zero on slices of
zero or infinite mass. -/
theorem normalizedSliceKernel_apply_toNNReal [SFinite ν] {g : α × β → ℝ}
    (hg : Measurable g) (x : α) (hg₀ : 0 ≤ᵐ[ν] (fun y => g (x, y))) :
    normalizedSliceKernel (fun p => (g p).toNNReal) ν hg.real_toNNReal x =
      ν.withDensity (fun y => ENNReal.ofReal (g (x, y) / ∫ z, g (x, z) ∂ν)) := by
  let mass := ∫⁻ y, ENNReal.ofReal (g (x, y)) ∂ν
  have hmass : (∫⁻ y, ((g (x, y)).toNNReal : ℝ≥0∞) ∂ν) = mass := by
    simp only [mass, ENNReal.ofNNReal_toNNReal]
  have hint : ∫ y, g (x, y) ∂ν = mass.toReal :=
    integral_eq_lintegral_of_nonneg_ae hg₀
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
  rw [hint, normalizedSliceKernel_apply]
  by_cases hz : mass = 0
  · rw [Measure.weighted_eq_zero_of_lintegral_eq_zero (hmass.trans hz)]
    simp [hz]
  · rw [withDensity_ofReal_div_eq_inv_smul hz, Measure.weighted_def, hmass]
    simp only [ENNReal.ofNNReal_toNNReal]

/-- Composing the first marginal with the normalized slices of a measurable density
recovers the joint measure when the slice mass is finite almost everywhere for the
first reference measure. The first marginal and second reference measure are s-finite.
This adapts Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem compProd_normalizedSliceKernel_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    (hw : Measurable w) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel w ν hw =
      (m.prod ν).withDensity W := by
  have hZ : Measurable Z := hw.coe_nnreal_ennreal.lintegral_prod_right'
  let d (x : α) (y : β) := W (x, y) / Z x
  have hfst : Measurable (fun p : α × β => Z p.1) := hZ.comp measurable_fst
  have hd : Measurable (Function.uncurry d) := hw.coe_nnreal_ennreal.div hfst
  calc
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel w ν hw =
        ((m.withDensity Z).prod ν).withDensity (Function.uncurry d) := by
      have hK : normalizedSliceKernel w ν hw = (Kernel.const α ν).withDensity d := by
        ext x : 1
        rw [normalizedSliceKernel_apply, Kernel.withDensity_apply _ hd, Kernel.const_apply,
          Measure.weighted_eq_withDensity ν (w := fun y => w (x, y))
            (hw.comp measurable_prodMk_left).aemeasurable]
        simp only [d, ENNReal.div_eq_inv_mul]
      have : IsFiniteKernel ((Kernel.const α ν).withDensity d) :=
        hK ▸ inferInstanceAs (IsFiniteKernel (normalizedSliceKernel w ν hw))
      simpa only [hK, Measure.compProd_const, Function.uncurry_def] using
        (Measure.compProd_withDensity (μ := m.withDensity Z) (κ := Kernel.const α ν) hd)
    _ = ((m.prod ν).withDensity fun p => Z p.1).withDensity (Function.uncurry d) := by
      rw [prod_withDensity_left hZ]
    _ = (m.prod ν).withDensity (fun p => Z p.1 * d p.1 p.2) :=
      (withDensity_mul _ hfst hd).symm
    _ = (m.prod ν).withDensity W :=
      withDensity_congr_ae (ae_mul_div_lintegral_prod_right hw.coe_nnreal_ennreal hfin)

/-- The normalized slice kernel disintegrates the weighted product when the slice
masses are finite almost everywhere and its first marginal is s-finite. -/
theorem isCondKernel_normalizedSliceKernel [SFinite ν] [SFinite (m.withDensity Z)]
    (hw : Measurable w) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    ((m.prod ν).withDensity W).IsCondKernel (normalizedSliceKernel w ν hw) :=
  ⟨by rw [Measure.fst_withDensity_prod hw.coe_nnreal_ennreal.aemeasurable,
    compProd_normalizedSliceKernel_eq_withDensity_prod hw hfin]⟩

/-- For a product density with a σ-finite first marginal, the normalized slice kernel agrees
with the chosen conditional kernel almost everywhere for that marginal. -/
theorem normalizedSliceKernel_ae_eq_sigmaFiniteCondKernel [StandardBorelSpace β] [Nonempty β]
    [SFinite ν] (hw : Measurable w) [SigmaFinite ((m.prod ν).withDensity W).fst] :
    normalizedSliceKernel w ν hw =ᵐ[((m.prod ν).withDensity W).fst]
      ((m.prod ν).withDensity W).sigmaFiniteCondKernel := by
  have : SigmaFinite (m.withDensity Z) :=
    Measure.fst_withDensity_prod (μ := m) (ν := ν) hw.coe_nnreal_ennreal.aemeasurable ▸
      (inferInstance : SigmaFinite ((m.prod ν).withDensity W).fst)
  have hfin : ∀ᵐ x ∂m, Z x ≠ ∞ :=
    ae_ne_top_of_sigmaFinite_withDensity hw.coe_nnreal_ennreal.lintegral_prod_right'.aemeasurable
  exact Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd _ _
    (isCondKernel_normalizedSliceKernel hw hfin).disintegrate

/-- The normalized slices are probability measures almost everywhere for the first
marginal density exactly when the slice mass is finite almost everywhere for the first
reference measure. -/
theorem ae_isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hw : Measurable w) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (normalizedSliceKernel w ν hw x)) ↔
      ∀ᵐ x ∂m, Z x ≠ ∞ := by
  simp only [normalizedSliceKernel_apply, Measure.isProbabilityMeasure_weighted_iff]
  rw [ae_withDensity_iff' hw.coe_nnreal_ennreal.lintegral_prod_right'.aemeasurable]
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  exact ⟨fun h ht => (h (by simp [ht])).2 ht, fun ht h0 => ⟨pos_iff_ne_zero.mpr h0, ht⟩⟩

end EpsilonEridani
