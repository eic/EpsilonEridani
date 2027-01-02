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

section NormalizedSliceKernel

variable {w : α × β → ℝ≥0∞}

local notation "Z" => fun x => ∫⁻ y, w (x, y) ∂ν

/-- Normalize each slice of a jointly measurable density against a fixed s-finite
reference measure. Nonmeasurable densities give the zero kernel. -/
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
    Kernel.withDensity_apply _ (measurable_div_lintegral_slice hw), Kernel.const_apply]

private theorem normalizedSliceKernel_apply_univ [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν x univ = Z x / Z x := by
  rw [normalizedSliceKernel_of_measurable hw,
    Kernel.withDensity_apply' _ (measurable_div_lintegral_slice hw), Kernel.const_apply,
    Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const _ (hw.comp measurable_prodMk_left)

/-- The normalized slices have uniformly bounded total mass. -/
instance [SFinite ν] : IsFiniteKernel (normalizedSliceKernel w ν) := by
  refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
  by_cases hw : Measurable w
  · rw [normalizedSliceKernel_apply_univ hw]
    exact ENNReal.div_self_le_one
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
    change ν.withDensity (fun y => ENNReal.ofReal (g (x, y)) / mass) = _
    simp_rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]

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
  have hd : Measurable (Function.uncurry d) := measurable_div_lintegral_slice hw
  have hcancel : (fun p => Z p.1 * d p.1 p.2) =ᵐ[m.prod ν] w := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hfst.mul hd) hw)).2 ?_
    filter_upwards [hfin] with x htop
    by_cases h0 : Z x = 0
    · have hslice : Measurable (fun y => w (x, y)) := hw.comp measurable_prodMk_left
      filter_upwards [(lintegral_eq_zero_iff hslice).1 h0] with y hy
      simpa [h0] using hy.symm
    · exact .of_forall fun y => ENNReal.mul_div_cancel h0 htop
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
    _ = (m.prod ν).withDensity w := withDensity_congr_ae hcancel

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

end NormalizedSliceKernel

/-- Replacing a real product density almost everywhere preserves its slice quotients
almost everywhere in both coordinates. -/
theorem ae_ae_div_integral_congr [SFinite m] [SFinite ν] {g h : α × β → ℝ}
    (heq : g =ᵐ[m.prod ν] h) :
    ∀ᵐ y ∂ν, (fun x => g (x, y) / ∫ z, g (z, y) ∂m) =ᵐ[m]
      fun x => h (x, y) / ∫ z, h (z, y) ∂m := by
  filter_upwards [Measure.ae_ae_snd_of_ae_prod m ν heq] with y hy
  filter_upwards [hy] with x hx
  rw [integral_congr_ae hy, hx]

local notation "Z" => fun x => ∫⁻ y, f (x, y) ∂ν

/-- A product-almost everywhere measurable density with almost everywhere finite slice mass
admits a finite kernel of normalized slices that reconstructs the joint measure with its
first marginal. The second reference measure and first marginal are s-finite. -/
theorem exists_compProd_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    (hf : AEMeasurable f (m.prod ν)) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    ∃ K : Kernel α β, IsFiniteKernel K ∧
      (∀ᵐ x ∂m.withDensity Z, K x = ν.withDensity fun y => f (x, y) / Z x) ∧
      (m.withDensity Z) ⊗ₘ K = (m.prod ν).withDensity f := by
  let g := hf.mk f
  let G (x : α) := ∫⁻ y, g (x, y) ∂ν
  have hg : Measurable g := hf.measurable_mk
  have hfg := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hZG : Z =ᵐ[m] G := hfg.mono fun _ hx => lintegral_congr_ae hx
  have hm := withDensity_congr_ae hZG
  have : SFinite (m.withDensity G) := hm ▸ inferInstanceAs (SFinite (m.withDensity Z))
  refine ⟨normalizedSliceKernel g ν, inferInstance, ?_, ?_⟩
  · filter_upwards [(withDensity_absolutelyContinuous m Z).ae_le hfg] with x hx
    rw [normalizedSliceKernel_apply hg, lintegral_congr_ae hx]
    exact withDensity_congr_ae (hx.mono fun _ hy => congrArg (· / G x) hy.symm)
  · have hGfin : ∀ᵐ x ∂m, G x ≠ ∞ := hfin.mp (hZG.mono fun _ heq hx => heq ▸ hx)
    rw [hm, compProd_normalizedSliceKernel_eq_withDensity_prod hg hGfin]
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

end EpsilonEridani
