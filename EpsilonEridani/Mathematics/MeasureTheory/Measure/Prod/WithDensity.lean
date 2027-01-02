/-
Copyright (c) 2027 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Lebesgue.BasicExtensions
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Weighted product measures

For s-finite reference measures, swapping the coordinates swaps the reference measures
and the arguments of the density. Integrating out the first coordinate gives the second
marginal density, with a real integral formula when the slices are almost everywhere integrable.
Multiplying normalized slices by their finite masses recovers the joint density almost everywhere.
-/

public section

namespace MeasureTheory.Measure

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Swapping the coordinates of a weighted product of s-finite measures swaps the
reference measures and precomposes the density with `Prod.swap`. This specializes Tau Ceti's
`MeasurableEquiv.map_withDensity` to the coordinate swap. -/
theorem map_swap_withDensity_prod {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite μ] [SFinite ν] (f : α × β → ℝ≥0∞) :
    ((μ.prod ν).withDensity f).map Prod.swap = (ν.prod μ).withDensity (fun p => f p.swap) := by
  have hsymm : ⇑(MeasurableEquiv.prodComm : α × β ≃ᵐ β × α).symm = Prod.swap :=
    funext fun p => MeasurableEquiv.symm_apply_eq _ |>.2
      (by simp only [MeasurableEquiv.coe_prodComm, Prod.swap_swap])
  simpa only [MeasurableEquiv.coe_prodComm, hsymm, Measure.prod_swap] using
    (MeasurableEquiv.prodComm : α × β ≃ᵐ β × α).map_withDensity (μ.prod ν) f

/-- For s-finite reference measures, integrating the joint density over the first coordinate
gives the density of the second marginal. This is Tau Ceti's `Measure.fst_withDensity_prod`
with the coordinates swapped. -/
theorem snd_withDensity_prod {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite μ] [SFinite ν] {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity (fun y => ∫⁻ x, f (x, y) ∂μ) := by
  rw [← Measure.fst_map_swap, map_swap_withDensity_prod]
  exact Measure.fst_withDensity_prod hf.prod_swap

/-- For s-finite reference measures, the second marginal of a nonnegative real density
with integrable slices almost everywhere has real density given by the slice integrals. -/
theorem snd_withDensity_prod_ofReal {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hf : AEMeasurable f (μ.prod ν))
    (h₀ : 0 ≤ᵐ[μ.prod ν] f) (hInt : ∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) :
    ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (f p))).snd =
      ν.withDensity (fun y => ENNReal.ofReal (∫ x, f (x, y) ∂μ)) := by
  rw [snd_withDensity_prod hf.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hInt, Measure.ae_ae_snd_of_ae_prod μ ν h₀] with y hy hy₀
  exact (ofReal_integral_eq_lintegral_ofReal hy hy₀).symm

end MeasureTheory.Measure

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β}

/-- Multiplying the normalized density by the slice mass recovers the joint density
almost everywhere when slice mass is finite almost everywhere. -/
theorem ae_mul_div_lintegral_prod_right [SFinite ν] {w : α × β → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∀ᵐ x ∂m, (∫⁻ y, w (x, y) ∂ν) ≠ ∞) :
    (fun p => (∫⁻ y, w (p.1, y) ∂ν) * (w p / ∫⁻ y, w (p.1, y) ∂ν)) =ᵐ[m.prod ν] w := by
  have hfst : Measurable (fun p : α × β => ∫⁻ y, w (p.1, y) ∂ν) :=
    hw.lintegral_prod_right'.comp measurable_fst
  have hEq := measurableSet_eq_fun (hfst.mul (hw.div hfst)) hw
  refine (Measure.ae_prod_iff_ae_ae hEq).2 ?_
  exact hfin.mono fun x hx =>
    ae_mul_div_lintegral_of_ne_top (hw.comp measurable_prodMk_left).aemeasurable hx

end EpsilonEridani
