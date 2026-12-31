/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Kernels from product densities

Composing a density's first marginal with its normalized slices recovers the joint measure
when the first marginal and second reference measure are s-finite, the kernel is s-finite,
and slice mass is finite almost everywhere for the first reference measure.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {f : α × β → ℝ≥0∞} {κ : Kernel α β}

/-- Swapping the coordinates of a product measure with density also swaps the reference
measures and precomposes the density with the inverse swap. -/
theorem map_swap_withDensity_prod [SFinite m] [SFinite ν] :
    ((m.prod ν).withDensity f).map Prod.swap = (ν.prod m).withDensity (fun p => f p.swap) := by
  calc
    _ = ((m.prod ν).map Prod.swap).withDensity (fun p => f p.swap) :=
      MeasurableEquiv.prodComm.measurableEmbedding.map_withDensity_comp _
    _ = _ := by rw [Measure.prod_swap]

local notation "Z" => fun x => ∫⁻ y, f (x, y) ∂ν

/-- A kernel given by normalized slices marginal-almost everywhere reconstructs the joint
measure when the slices have finite mass almost everywhere for the first reference measure.
This generalizes the reconstruction argument in Tau Ceti's
`Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem compProd_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    [IsSFiniteKernel κ] (hf : AEMeasurable f (m.prod ν))
    (hκ : ∀ᵐ x ∂m.withDensity Z, κ x = ν.withDensity fun y => f (x, y) / Z x)
    (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ κ = (m.prod ν).withDensity f := by
  let g := hf.mk f
  let w (x : α) := ∫⁻ y, g (x, y) ∂ν
  have hg : Measurable g := hf.measurable_mk
  have hw : Measurable w := hg.lintegral_prod_right'
  have hfg : ∀ᵐ x ∂m, ∀ᵐ y ∂ν, f (x, y) = g (x, y) :=
    Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hZw : Z =ᵐ[m] w := hfg.mono fun _ hx => lintegral_congr_ae hx
  have hm := withDensity_congr_ae hZw
  have : SFinite (m.withDensity w) := hm ▸ inferInstanceAs (SFinite (m.withDensity Z))
  let d (x : α) (y : β) := g (x, y) / w x
  have hfst : Measurable (fun p : α × β => w p.1) := hw.comp measurable_fst
  have hd : Measurable (fun p : α × β => d p.1 p.2) := hg.div hfst
  have hslice (x : α) : Measurable (fun y => g (x, y)) := hg.comp measurable_prodMk_left
  let K := (Kernel.const α ν).withDensity d
  have hK (x : α) : K x = ν.withDensity (d x) := by
    rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]
  have : IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, fun x => by
    rw [hK, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [d, div_eq_mul_inv]
    rw [lintegral_mul_const _ (hslice x)]
    exact ENNReal.mul_inv_le_one _⟩
  have hκK : κ =ᵐ[m.withDensity w] K := by
    rw [← hm]
    filter_upwards [hκ, (withDensity_absolutelyContinuous m Z).ae_le hfg] with x hx hxe
    rw [hx, hK, lintegral_congr_ae hxe]
    exact withDensity_congr_ae (hxe.mono fun y hy => congrArg (· / w x) hy)
  rw [hm, Measure.compProd_congr hκK, Measure.compProd_withDensity hd,
    Measure.compProd_const, prod_withDensity_left hw,
    ← withDensity_mul _ hfst hd, withDensity_congr_ae hf.ae_eq_mk]
  apply withDensity_congr_ae
  refine (Measure.ae_prod_iff_ae_ae (μ := m) (ν := ν)
    (p := fun p => w p.1 * d p.1 p.2 = g p)
    (measurableSet_eq_fun (hfst.mul hd) hg)).2 ?_
  filter_upwards [hfin, hZw] with x hx heq
  have htop : w x ≠ ∞ := heq ▸ hx
  by_cases h0 : w x = 0
  · have hg0 := (lintegral_eq_zero_iff (hslice x)).1 h0
    filter_upwards [hg0] with y hy
    simp [h0, show g (x, y) = 0 from hy]
  · exact .of_forall fun y => ENNReal.mul_div_cancel h0 htop

/-- If a kernel slice has probability mass one exactly at positive real weight, almost
every slice for the weighted measure has probability mass one precisely when the weight is
finite almost everywhere for the reference measure. -/
theorem ae_isProbabilityMeasure_iff_ae_ne_top {w : α → ℝ≥0∞} (hw : AEMeasurable w m)
    (hκ : ∀ᵐ x ∂m.withDensity w, IsProbabilityMeasure (κ x) ↔ 0 < (w x).toReal) :
    (∀ᵐ x ∂m.withDensity w, IsProbabilityMeasure (κ x)) ↔ ∀ᵐ x ∂m, w x ≠ ∞ := by
  rw [Filter.eventually_congr hκ, ae_withDensity_iff' hw]
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  rw [ENNReal.toReal_pos_iff, pos_iff_ne_zero, lt_top_iff_ne_top]
  refine ⟨fun h ht => ?_, fun h h0 => ⟨h0, h⟩⟩
  exact (h (by simp [ht])).2 ht

end EpsilonEridani
