/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Probability.Kernel.Composition.WithDensity
import EpsilonEridani.Mathematics.MeasureTheory.Integral.ProdExtensions
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Kernels from product densities

`normalizedSliceKernel` builds a finite kernel from a jointly measurable density and an
s-finite second reference measure. Slices with positive finite mass have mass one. Slices of
zero or infinite mass give the zero measure. Composing with an s-finite first marginal
recovers the joint measure when slice mass is finite almost everywhere for the first
reference measure. The construction and mass calculation adapt the finite product-density
formula in Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {w : α × β → ℝ≥0∞}

local notation "Z" => fun x => ∫⁻ y, w (x, y) ∂ν

/-- Normalize each slice of a jointly measurable density against a fixed s-finite
reference measure. Positive finite slices have mass one, while zero and infinite slices
give the zero measure. Nonmeasurable densities give the zero kernel. -/
noncomputable def normalizedSliceKernel (w : α × β → ℝ≥0∞) (ν : Measure β) [SFinite ν] :
    Kernel α β := by
  classical
  exact if Measurable w then
    (Kernel.const α ν).withDensity fun x y => w (x, y) / ∫⁻ z, w (x, z) ∂ν
  else 0

/-- Nonmeasurable densities give the zero kernel. -/
@[simp]
theorem normalizedSliceKernel_of_not_measurable [SFinite ν] (hw : ¬ Measurable w) :
    normalizedSliceKernel w ν = 0 := by
  rw [normalizedSliceKernel, ite_eq_right hw]

/-- For a jointly measurable density, the normalized slice kernel weights the constant
reference kernel by the slice density divided by its mass. -/
theorem normalizedSliceKernel_of_measurable [SFinite ν] (hw : Measurable w) :
    normalizedSliceKernel w ν =
      (Kernel.const α ν).withDensity fun x y => w (x, y) / Z x := by
  rw [normalizedSliceKernel, ite_eq_left hw]

/-- Each fibre has density given by its weight divided by the slice mass. -/
theorem normalizedSliceKernel_apply [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν x = ν.withDensity (fun y => w (x, y) / Z x) := by
  rw [normalizedSliceKernel_of_measurable hw,
    Kernel.withDensity_apply _ hw.div_lintegral_slice, Kernel.const_apply]

/-- The total mass of a normalized slice is the slice mass divided by itself. -/
theorem normalizedSliceKernel_apply_univ [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν x univ = Z x / Z x := by
  rw [normalizedSliceKernel_of_measurable hw,
    Kernel.withDensity_apply' _ hw.div_lintegral_slice, Kernel.const_apply,
    Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const _ (hw.comp measurable_prodMk_left)

/-- The normalized slices have uniformly bounded total mass. -/
instance [SFinite ν] : IsFiniteKernel (normalizedSliceKernel w ν) := by
  refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
  by_cases hw : Measurable w
  · have hcond : normalizedSliceKernel w ν x =
        ProbabilityTheory.cond (ν.withDensity fun y => w (x, y)) univ := by
      rw [normalizedSliceKernel_apply hw, ProbabilityTheory.cond, Measure.restrict_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simpa only [Pi.smul_def, smul_eq_mul, ENNReal.div_eq_inv_mul, Function.comp_def] using
        (withDensity_smul (μ := ν) (Z x)⁻¹ (hw.comp measurable_prodMk_left))
    rw [hcond]
    exact prob_le_one
  · simp [hw]

/-- A slice of a measurable density gives the zero measure exactly when its mass is zero
or infinite. -/
@[simp]
theorem normalizedSliceKernel_apply_eq_zero_iff [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν x = 0 ↔ Z x = 0 ∨ Z x = ∞ := by
  rw [← Measure.measure_univ_eq_zero, normalizedSliceKernel_apply_univ hw, ENNReal.div_eq_zero_iff]

/-- A slice of a measurable density gives a probability measure exactly when its mass is
positive and finite. -/
@[simp]
theorem isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hw : Measurable w) (x : α) :
    IsProbabilityMeasure (normalizedSliceKernel w ν x) ↔ 0 < Z x ∧ Z x ≠ ∞ := by
  rw [isProbabilityMeasure_iff, normalizedSliceKernel_apply_univ hw]
  constructor
  · intro h
    have hpos : 0 < Z x / Z x := h.symm ▸ zero_lt_one
    obtain ⟨h0, ht⟩ := ENNReal.div_pos_iff.1 hpos
    exact ⟨pos_iff_ne_zero.2 h0, ht⟩
  · rintro ⟨hpos, hfin⟩
    exact ENNReal.div_self hpos.ne' hfin

/-- Normalizing a measurable real density on an almost everywhere nonnegative slice gives
the density divided by its Bochner integral. The resulting measure is zero on slices of
zero or infinite mass. -/
theorem normalizedSliceKernel_apply_ofReal [SFinite ν] {g : α × β → ℝ}
    (hg : Measurable g) (x : α) (hg₀ : 0 ≤ᵐ[ν] (fun y => g (x, y))) :
    normalizedSliceKernel (fun p => ENNReal.ofReal (g p)) ν x =
      ν.withDensity (fun y => ENNReal.ofReal (g (x, y) / ∫ z, g (x, z) ∂ν)) := by
  let mass := ∫⁻ y, ENNReal.ofReal (g (x, y)) ∂ν
  have hint : ∫ y, g (x, y) ∂ν = mass.toReal :=
    integral_eq_lintegral_of_nonneg_ae hg₀
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
  rw [hint]
  by_cases hz : mass = 0 ∨ mass = ∞
  · rw [(normalizedSliceKernel_apply_eq_zero_iff hg.ennreal_ofReal x).2 hz,
      (ENNReal.toReal_eq_zero_iff mass).2 hz]
    simp
  · obtain ⟨h0, ht⟩ := not_or.mp hz
    rw [normalizedSliceKernel_apply hg.ennreal_ofReal]
    simp_rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht, mass]

/-- Multiplying the normalized density by the slice mass recovers the joint density
almost everywhere when slice mass is finite almost everywhere. -/
theorem ae_mul_div_lintegral_slice [SFinite ν] (hw : Measurable w)
    (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (fun p => Z p.1 * (w p / Z p.1)) =ᵐ[m.prod ν] w := by
  have hfst : Measurable (fun p : α × β => Z p.1) :=
    hw.lintegral_prod_right'.comp measurable_fst
  have hEq := measurableSet_eq_fun (hfst.mul (hw.div_lintegral_slice (ν := ν))) hw
  refine (Measure.ae_prod_iff_ae_ae hEq).2 ?_
  filter_upwards [hfin] with x htop
  by_cases h0 : Z x = 0
  · have hslice : Measurable (fun y => w (x, y)) := hw.comp measurable_prodMk_left
    filter_upwards [(lintegral_eq_zero_iff hslice).1 h0] with y hy
    simpa [h0] using hy.symm
  · exact .of_forall fun y => ENNReal.mul_div_cancel h0 htop

/-- Composing the first marginal with the normalized slices of a measurable density
recovers the joint measure when the slice mass is finite almost everywhere for the
first reference measure. The first marginal and second reference measure are s-finite.
This adapts Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem compProd_normalizedSliceKernel_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    (hw : Measurable w) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel w ν =
      (m.prod ν).withDensity w := by
  have hZ : Measurable Z := hw.lintegral_prod_right'
  let d (x : α) (y : β) := w (x, y) / Z x
  have hfst : Measurable (fun p : α × β => Z p.1) := hZ.comp measurable_fst
  have hd : Measurable (Function.uncurry d) := hw.div_lintegral_slice
  calc
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel w ν =
        ((m.withDensity Z).prod ν).withDensity (Function.uncurry d) := by
      have hK : normalizedSliceKernel w ν = (Kernel.const α ν).withDensity d :=
        normalizedSliceKernel_of_measurable hw
      have : IsFiniteKernel ((Kernel.const α ν).withDensity d) :=
        hK ▸ inferInstanceAs (IsFiniteKernel (normalizedSliceKernel w ν))
      simpa only [hK, Measure.compProd_const, Function.uncurry_def] using
        (Measure.compProd_withDensity (μ := m.withDensity Z) (κ := Kernel.const α ν) hd)
    _ = ((m.prod ν).withDensity fun p => Z p.1).withDensity (Function.uncurry d) := by
      rw [prod_withDensity_left hZ]
    _ = (m.prod ν).withDensity (fun p => Z p.1 * d p.1 p.2) :=
      (withDensity_mul _ hfst hd).symm
    _ = (m.prod ν).withDensity w := withDensity_congr_ae (ae_mul_div_lintegral_slice hw hfin)

/-- The normalized slices are probability measures almost everywhere for the first
marginal density exactly when the slice mass is finite almost everywhere for the first
reference measure. -/
theorem ae_isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hw : Measurable w) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (normalizedSliceKernel w ν x)) ↔
      ∀ᵐ x ∂m, Z x ≠ ∞ := by
  simp only [isProbabilityMeasure_normalizedSliceKernel_iff hw]
  rw [ae_withDensity_iff' hw.lintegral_prod_right'.aemeasurable]
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  exact ⟨fun h ht => (h (by simp [ht])).2 ht, fun ht h0 => ⟨pos_iff_ne_zero.mpr h0, ht⟩⟩

end EpsilonEridani
