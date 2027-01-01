/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Kernels from product densities

`normalizedSliceKernel` builds a finite kernel from a jointly measurable density and an
s-finite second reference measure. Composing a density's first marginal with its normalized
slices recovers the joint measure when the first marginal, second reference measure and
kernel are s-finite, the density is almost-everywhere measurable for the product measure,
and slice mass is finite almost everywhere for the first reference measure.
If the first marginal is σ-finite and the second space is nonempty and standard Borel,
a product-almost everywhere measurable density gives a formula for the chosen σ-finite
disintegration.
-/

public section

namespace EpsilonEridani

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {f : α × β → ℝ≥0∞} {κ : Kernel α β}

local notation "Z" => fun x => ∫⁻ y, f (x, y) ∂ν

/-- Divide each slice of a jointly measurable density by its mass against the s-finite
reference measure. Each slice has mass at most one. For a nonmeasurable density, the
result is the zero kernel. -/
noncomputable def normalizedSliceKernel (ν : Measure β) [SFinite ν] (f : α × β → ℝ≥0∞) :
    Kernel α β := by
  classical
  exact if Measurable f then
    (Kernel.const α ν).withDensity fun x y => f (x, y) / ∫⁻ z, f (x, z) ∂ν
  else 0

/-- A nonmeasurable density gives the zero kernel. -/
@[simp]
theorem normalizedSliceKernel_of_not_measurable [SFinite ν] (hf : ¬ Measurable f) :
    normalizedSliceKernel ν f = 0 := by
  rw [normalizedSliceKernel, ite_eq_right hf]

/-- Each kernel slice has density given by the joint density divided by the slice mass. -/
theorem normalizedSliceKernel_apply [SFinite ν] (hf : Measurable f) (x : α) :
    normalizedSliceKernel ν f x = ν.withDensity (fun y => f (x, y) / Z x) := by
  rw [normalizedSliceKernel, ite_eq_left hf,
    Kernel.withDensity_apply _ (measurable_div_lintegral_slice hf), Kernel.const_apply]

/-- The kernel slice has total mass given by the extended slice mass divided by itself. -/
theorem normalizedSliceKernel_apply_univ [SFinite ν] (hf : Measurable f) (x : α) :
    normalizedSliceKernel ν f x univ = Z x / Z x := by
  rw [normalizedSliceKernel_apply hf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [div_eq_mul_inv]
  have hslice : Measurable (fun y => f (x, y)) := hf.comp measurable_prodMk_left
  exact lintegral_mul_const _ hslice

/-- A normalized slice is a probability measure exactly when its original mass is finite
and nonzero. -/
@[simp]
theorem isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hf : Measurable f) (x : α) :
    IsProbabilityMeasure (normalizedSliceKernel ν f x) ↔ Z x ≠ 0 ∧ Z x ≠ ∞ := by
  rw [isProbabilityMeasure_iff, normalizedSliceKernel_apply_univ hf]
  by_cases h0 : Z x = 0
  · simp [h0]
  by_cases ht : Z x = ∞
  · simp [ht]
  simp [ENNReal.div_self h0 ht, h0, ht]

/-- A normalized slice is the zero measure exactly when its original mass is zero or infinite. -/
@[simp]
theorem normalizedSliceKernel_apply_eq_zero_iff [SFinite ν] (hf : Measurable f) (x : α) :
    normalizedSliceKernel ν f x = 0 ↔ Z x = 0 ∨ Z x = ∞ := by
  rw [← Measure.measure_univ_eq_zero, normalizedSliceKernel_apply_univ hf, ENNReal.div_eq_zero_iff]

/-- The total mass of a normalized slice is at most one. -/
theorem normalizedSliceKernel_apply_univ_le_one [SFinite ν] (x : α) :
    normalizedSliceKernel ν f x univ ≤ 1 := by
  by_cases hf : Measurable f
  · rw [normalizedSliceKernel_apply_univ hf]
    exact ENNReal.div_self_le_one
  · simp [hf]

/-- The normalized slices have uniformly bounded total mass. -/
instance [SFinite ν] : IsFiniteKernel (normalizedSliceKernel ν f) :=
  ⟨1, ENNReal.one_lt_top, normalizedSliceKernel_apply_univ_le_one⟩

/-- Composing the first marginal with the normalized slices of a measurable density
recovers the joint measure when the slice mass is finite almost everywhere for the
first reference measure. The first marginal and second reference measure are s-finite.
This adapts Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem compProd_normalizedSliceKernel_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    (hf : Measurable f) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel ν f = (m.prod ν).withDensity f := by
  have hZ : Measurable Z := hf.lintegral_prod_right'
  let d (x : α) (y : β) := f (x, y) / Z x
  have hfst : Measurable (fun p : α × β => Z p.1) := hZ.comp measurable_fst
  have hd : Measurable (Function.uncurry d) := measurable_div_lintegral_slice hf
  have hcancel : (fun p => Z p.1 * d p.1 p.2) =ᵐ[m.prod ν] f := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hfst.mul hd) hf)).2 ?_
    filter_upwards [hfin] with x htop
    by_cases h0 : Z x = 0
    · have hslice : Measurable (fun y => f (x, y)) := hf.comp measurable_prodMk_left
      filter_upwards [(lintegral_eq_zero_iff hslice).1 h0] with y hy
      simpa [h0] using hy.symm
    · exact .of_forall fun y => ENNReal.mul_div_cancel h0 htop
  calc
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel ν f =
        ((m.withDensity Z).prod ν).withDensity (Function.uncurry d) := by
      have hK : normalizedSliceKernel ν f = (Kernel.const α ν).withDensity d := by
        rw [normalizedSliceKernel, ite_eq_left hf]
      have : IsFiniteKernel ((Kernel.const α ν).withDensity d) :=
        hK ▸ inferInstanceAs (IsFiniteKernel (normalizedSliceKernel ν f))
      simpa only [hK, Measure.compProd_const, Function.uncurry_def] using
        (Measure.compProd_withDensity (μ := m.withDensity Z) (κ := Kernel.const α ν) hd)
    _ = ((m.prod ν).withDensity fun p => Z p.1).withDensity (Function.uncurry d) := by
      rw [prod_withDensity_left hZ]
    _ = (m.prod ν).withDensity (fun p => Z p.1 * d p.1 p.2) :=
      (withDensity_mul _ hfst hd).symm
    _ = (m.prod ν).withDensity f := withDensity_congr_ae hcancel

/-- A product-almost everywhere measurable density with almost everywhere finite slice mass
admits a finite kernel of normalized slices that reconstructs the joint measure with its
first marginal. The second reference measure and first marginal are s-finite. -/
theorem exists_compProd_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    (hf : AEMeasurable f (m.prod ν)) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    ∃ K : Kernel α β, IsFiniteKernel K ∧
      (∀ᵐ x ∂m.withDensity Z, K x = ν.withDensity fun y => f (x, y) / Z x) ∧
      (m.withDensity Z) ⊗ₘ K = (m.prod ν).withDensity f := by
  let g := hf.mk f
  let w (x : α) := ∫⁻ y, g (x, y) ∂ν
  have hg : Measurable g := hf.measurable_mk
  have hfg : ∀ᵐ x ∂m, ∀ᵐ y ∂ν, f (x, y) = g (x, y) :=
    Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hZw : Z =ᵐ[m] w := hfg.mono fun _ hx => lintegral_congr_ae hx
  have hm := withDensity_congr_ae hZw
  have : SFinite (m.withDensity w) := hm ▸ inferInstanceAs (SFinite (m.withDensity Z))
  refine ⟨normalizedSliceKernel ν g, inferInstance, ?_, ?_⟩
  · filter_upwards [(withDensity_absolutelyContinuous m Z).ae_le hfg] with x hxe
    rw [normalizedSliceKernel_apply hg, lintegral_congr_ae hxe]
    exact withDensity_congr_ae (hxe.mono fun y hy => congrArg (· / w x) hy.symm)
  · have hwfin : ∀ᵐ x ∂m, w x ≠ ∞ :=
      hfin.mp (hZw.mono fun _ heq hx => heq ▸ hx)
    rw [hm, compProd_normalizedSliceKernel_eq_withDensity_prod hg hwfin]
    exact withDensity_congr_ae hf.ae_eq_mk.symm

/-- A kernel given by normalized slices marginal-almost everywhere reconstructs the joint
measure. The second reference measure, first marginal, and kernel are s-finite, the
joint density is almost-everywhere measurable, and the slice mass is finite almost
everywhere for the first reference measure. This generalizes the reconstruction argument
in Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem compProd_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    [IsSFiniteKernel κ] (hf : AEMeasurable f (m.prod ν))
    (hκ : ∀ᵐ x ∂m.withDensity Z, κ x = ν.withDensity fun y => f (x, y) / Z x)
    (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ κ = (m.prod ν).withDensity f := by
  obtain ⟨K, _, hK, hrec⟩ := exists_compProd_eq_withDensity_prod hf hfin
  have heq : κ =ᵐ[m.withDensity Z] K :=
    hκ.mp (hK.mono fun _ hx hy => hy.trans hx.symm)
  rw [Measure.compProd_congr heq, hrec]

/-- A product density that is almost-everywhere measurable for the product measure and
has σ-finite first marginal disintegrates into its normalized slices, almost everywhere
for that marginal. The second space is nonempty and standard Borel. If the second
reference measure is not s-finite, the product measure is zero. -/
theorem sigmaFiniteCondKernel_ae_eq_withDensity_of_eq_withDensity_prod
    [StandardBorelSpace β] [Nonempty β]
    {P : Measure (α × β)} [SigmaFinite P.fst]
    (hP : P = (m.prod ν).withDensity f) (hf : AEMeasurable f (m.prod ν)) :
    ∀ᵐ x ∂P.fst, P.sigmaFiniteCondKernel x = ν.withDensity fun y => f (x, y) / Z x := by
  by_cases hν : SFinite ν
  · have hfst : P.fst = m.withDensity Z := hP ▸ Measure.fst_withDensity_prod hf
    have : SigmaFinite (m.withDensity Z) := hfst ▸ inferInstanceAs (SigmaFinite P.fst)
    have hfin := ae_ne_top_of_sigmaFinite_withDensity hf.lintegral_prod_right'
    obtain ⟨K, _, hK, hrec⟩ := exists_compProd_eq_withDensity_prod hf hfin
    have hrec' : P.fst ⊗ₘ K = P := by rw [hfst, hrec, hP]
    have heq := Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd P K hrec'
    rw [← hfst] at hK
    filter_upwards [heq, hK] with x hx hKx using hx.symm.trans hKx
  · simp [Measure.prod_eq_zero_of_not_sfinite hν] at hP
    simp [hP]

/-- The normalized slices are probability measures almost everywhere for the first
marginal density exactly when the slice mass is finite almost everywhere for the first
reference measure. -/
theorem ae_isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hf : Measurable f) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (normalizedSliceKernel ν f x)) ↔
      ∀ᵐ x ∂m, Z x ≠ ∞ := by
  simp only [isProbabilityMeasure_normalizedSliceKernel_iff hf]
  rw [ae_withDensity_iff' hf.lintegral_prod_right'.aemeasurable]
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  exact ⟨fun h ht => (h (by simp [ht])).2 ht, fun ht h0 => ⟨h0, ht⟩⟩

end EpsilonEridani
