/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Kernels from product densities

Composing a density's first marginal with its normalized slices recovers the joint measure
when almost every slice has finite mass. The proof uses Tau Ceti's
`Measure.withDensity_prod_apply` to integrate the joint density over sections.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℝ≥0∞}
  {κ : Kernel α β}

local notation "Z" => fun x => ∫⁻ y, f (x, y) ∂ν

/-- A kernel given by normalized slices reconstructs the joint measure when the slices have
finite mass almost everywhere for the reference measure and the first marginal is s-finite. -/
theorem compProd_eq_withDensity_prod [SFinite (m.withDensity Z)] (hf : Measurable f)
    (hκ : ∀ x, κ x = ν.withDensity fun y => f (x, y) / Z x)
    (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ κ = (m.prod ν).withDensity f := by
  have hmeas (x : α) : Measurable (fun y => f (x, y)) := hf.comp measurable_prodMk_left
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun x => by
    rw [hκ, withDensity_apply _ .univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hmeas x)]
    exact ENNReal.mul_inv_le_one _⟩
  ext s hs
  rw [Measure.compProd_apply hs, Measure.withDensity_prod_apply hf.aemeasurable hs,
    lintegral_withDensity_eq_lintegral_mul _ hf.lintegral_prod_right'
      (Kernel.measurable_kernel_prodMk_left hs)]
  apply lintegral_congr_ae
  filter_upwards [hfin] with x hx
  by_cases hz : Z x = 0
  · have hzero : (∫⁻ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν) = 0 :=
      nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral (Prod.mk x ⁻¹' s) _).trans_eq hz)
    simp [Pi.mul_apply, hz, hzero]
  · rw [Pi.mul_apply, hκ, withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_const_mul _ ((hmeas x).div_const _)]
    exact lintegral_congr fun y => ENNReal.mul_div_cancel hz hx

/-- For a kernel whose slices are probability measures exactly at positive real slice mass,
the probability property holds marginal-almost everywhere precisely when slice mass is
finite almost everywhere for the reference measure. -/
theorem ae_isProbabilityMeasure_iff_ae_lintegral_ne_top (hf : Measurable f)
    (hκ : ∀ x, IsProbabilityMeasure (κ x) ↔ 0 < (Z x).toReal) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (κ x)) ↔ ∀ᵐ x ∂m, Z x ≠ ∞ := by
  rw [ae_withDensity_iff hf.lintegral_prod_right']
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  rw [hκ, ENNReal.toReal_pos_iff, pos_iff_ne_zero, lt_top_iff_ne_top]
  refine ⟨fun h ht => ?_, fun h h0 => ⟨h0, h⟩⟩
  have h0 : Z x ≠ 0 := by simp [ht]
  exact (h h0).2 ht

end EpsilonEridani
