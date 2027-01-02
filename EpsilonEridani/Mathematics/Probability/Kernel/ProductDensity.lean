/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Prod.WithDensity
import EpsilonEridani.Mathematics.MeasureTheory.Measure.WithDensityExtensions
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Kernels from product densities

`normalizedSliceKernel` builds a finite kernel from a jointly measurable density and an
s-finite second reference measure. Slices with positive finite mass have mass one. Slices of
zero or infinite mass give the zero measure. Composing with an s-finite first marginal
recovers the joint measure when slice mass is finite almost everywhere for the first
reference measure. The reconstruction
adapts the finite product-density formula in Tau Ceti's
`Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. With a σ-finite first marginal,
the normalized slices agree almost everywhere with Tau Ceti's `Measure.sigmaFiniteCondKernel`
when the second space is nonempty and standard Borel.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {w : α × β → ℝ≥0∞}

local notation "Z" => fun x => ∫⁻ y, w (x, y) ∂ν
local notation "d" => fun x y => w (x, y) / Z x

private theorem measurable_normalizedSliceDensity [SFinite ν] (hw : Measurable w) :
    Measurable (Function.uncurry d) :=
  hw.div (hw.lintegral_prod_right'.comp measurable_fst)

/-- Normalize each slice of a jointly measurable density against a fixed s-finite
reference measure. Positive finite slices have mass one, while zero and infinite slices
give the zero measure. -/
noncomputable def normalizedSliceKernel (w : α × β → ℝ≥0∞) (ν : Measure β) [SFinite ν]
    (_hw : Measurable w) : Kernel α β :=
  (Kernel.const α ν).withDensity (fun x y => w (x, y) / ∫⁻ z, w (x, z) ∂ν)

/-- Each fibre has density given by the slice divided by its mass. -/
theorem normalizedSliceKernel_apply [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν hw x = ν.withDensity (d x) := by
  rw [normalizedSliceKernel, Kernel.withDensity_apply _ (measurable_normalizedSliceDensity hw),
    Kernel.const_apply]

/-- The total mass of a normalized slice is the slice mass divided by itself. -/
theorem normalizedSliceKernel_apply_univ [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν hw x univ = Z x / Z x := by
  rw [normalizedSliceKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [ENNReal.div_eq_inv_mul]
  exact lintegral_const_mul _ (hw.comp measurable_prodMk_left)

/-- A normalized slice vanishes exactly when its mass is zero or infinite. -/
theorem normalizedSliceKernel_apply_eq_zero_iff [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν hw x = 0 ↔ Z x = 0 ∨ Z x = ∞ := by
  rw [← Measure.measure_univ_eq_zero, normalizedSliceKernel_apply_univ, ENNReal.div_eq_inv_mul]
  simp only [mul_eq_zero, ENNReal.inv_eq_zero, or_comm]

/-- A normalized slice is a probability measure exactly when its mass is positive and finite. -/
theorem isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hw : Measurable w) (x : α) :
    IsProbabilityMeasure (normalizedSliceKernel w ν hw x) ↔ 0 < Z x ∧ Z x ≠ ∞ := by
  rw [isProbabilityMeasure_iff, normalizedSliceKernel_apply_univ]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ENNReal.div_self h.1.ne' h.2⟩
  · exact pos_iff_ne_zero.mpr fun h0 => by simp [h0] at h
  · exact fun ht => by simp [ht] at h

/-- The normalized slices have uniformly bounded total mass. -/
instance [SFinite ν] (hw : Measurable w) : IsFiniteKernel (normalizedSliceKernel w ν hw) := by
  refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
  rw [normalizedSliceKernel_apply_univ]
  exact ENNReal.div_self_le_one

/-- Normalizing a measurable real density on an almost everywhere nonnegative slice gives
the density divided by its Bochner integral. The resulting measure is zero on slices of
zero or infinite mass. -/
theorem normalizedSliceKernel_apply_ofReal [SFinite ν] {g : α × β → ℝ}
    (hg : Measurable g) (x : α) (hg₀ : 0 ≤ᵐ[ν] (fun y => g (x, y))) :
    normalizedSliceKernel (fun p => ENNReal.ofReal (g p)) ν hg.ennreal_ofReal x =
      ν.withDensity (fun y => ENNReal.ofReal (g (x, y) / ∫ z, g (x, z) ∂ν)) := by
  let mass := ∫⁻ y, ENNReal.ofReal (g (x, y)) ∂ν
  have hint : ∫ y, g (x, y) ∂ν = mass.toReal :=
    integral_eq_lintegral_of_nonneg_ae hg₀
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
  rw [hint]
  by_cases hz : mass = 0
  · rw [(normalizedSliceKernel_apply_eq_zero_iff hg.ennreal_ofReal x).2 (.inl hz)]
    simp [hz]
  · rw [withDensity_ofReal_div_eq_inv_smul hz, normalizedSliceKernel_apply]
    simpa only [ENNReal.div_eq_inv_mul, Pi.smul_def, smul_eq_mul, Function.comp_def, mass] using
      (withDensity_smul (μ := ν) mass⁻¹ (hg.comp measurable_prodMk_left).ennreal_ofReal)

/-- The normalized slice kernel disintegrates the weighted product when the slice
masses are finite almost everywhere and its first marginal is s-finite.
This adapts Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem isCondKernel_normalizedSliceKernel [SFinite ν] [SFinite (m.withDensity Z)]
    (hw : Measurable w) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    ((m.prod ν).withDensity w).IsCondKernel (normalizedSliceKernel w ν hw) := by
  constructor
  rw [Measure.fst_withDensity_prod hw.aemeasurable]
  have hZ : Measurable Z := hw.lintegral_prod_right'
  have hfst : Measurable (fun p : α × β => Z p.1) := hZ.comp measurable_fst
  calc
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel w ν hw =
        ((m.withDensity Z).prod ν).withDensity (Function.uncurry d) := by
      have : IsFiniteKernel ((Kernel.const α ν).withDensity d) :=
        inferInstanceAs (IsFiniteKernel (normalizedSliceKernel w ν hw))
      simpa only [normalizedSliceKernel, Measure.compProd_const, Function.uncurry_def] using
        (Measure.compProd_withDensity (μ := m.withDensity Z) (κ := Kernel.const α ν)
          (measurable_normalizedSliceDensity hw))
    _ = ((m.prod ν).withDensity fun p => Z p.1).withDensity (Function.uncurry d) := by
      rw [prod_withDensity_left hZ]
    _ = (m.prod ν).withDensity (fun p => Z p.1 * d p.1 p.2) :=
      (withDensity_mul _ hfst (measurable_normalizedSliceDensity hw)).symm
    _ = (m.prod ν).withDensity w :=
      withDensity_congr_ae (ae_mul_div_lintegral_prod_right hw.aemeasurable hfin)

/-- For a product density with a σ-finite first marginal, an s-finite second reference measure,
and a nonempty standard Borel second space, the normalized slice kernel agrees with the
chosen conditional kernel almost everywhere for the first marginal. -/
theorem normalizedSliceKernel_ae_eq_sigmaFiniteCondKernel [StandardBorelSpace β] [Nonempty β]
    [SFinite ν] (hw : Measurable w) [SigmaFinite ((m.prod ν).withDensity w).fst] :
    normalizedSliceKernel w ν hw =ᵐ[((m.prod ν).withDensity w).fst]
      ((m.prod ν).withDensity w).sigmaFiniteCondKernel := by
  have : SigmaFinite (m.withDensity Z) :=
    Measure.fst_withDensity_prod (μ := m) (ν := ν) hw.aemeasurable ▸
      (inferInstance : SigmaFinite ((m.prod ν).withDensity w).fst)
  have hfin : ∀ᵐ x ∂m, Z x ≠ ∞ :=
    ae_ne_top_of_sigmaFinite_withDensity hw.lintegral_prod_right'.aemeasurable
  exact Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd _ _
    (isCondKernel_normalizedSliceKernel hw hfin).disintegrate

/-- The normalized slices are probability measures almost everywhere for the first
marginal density exactly when the slice mass is finite almost everywhere for the first
reference measure. -/
theorem ae_isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hw : Measurable w) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (normalizedSliceKernel w ν hw x)) ↔
      ∀ᵐ x ∂m, Z x ≠ ∞ := by
  simp only [isProbabilityMeasure_normalizedSliceKernel_iff]
  rw [ae_withDensity_iff' hw.lintegral_prod_right'.aemeasurable]
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  exact ⟨fun h ht => (h (by simp [ht])).2 ht, fun ht h0 => ⟨pos_iff_ne_zero.mpr h0, ht⟩⟩

end EpsilonEridani
