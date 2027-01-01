/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Measure.Weighted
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
open scoped ENNReal NNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {m : Measure α} {ν : Measure β} {f : α × β → ℝ≥0∞} {κ : Kernel α β}

section NormalizedSliceKernel

variable {w : α × β → ℝ≥0}

local notation "Z" => fun x => ∫⁻ y, (w (x, y) : ℝ≥0∞) ∂ν

/-- Bundle Tau Ceti's normalized weighted measures as a kernel for jointly measurable
weights against a fixed s-finite reference measure. Nonmeasurable weights give the zero kernel. -/
noncomputable def normalizedSliceKernel (w : α × β → ℝ≥0) (ν : Measure β) [SFinite ν] :
    Kernel α β := by
  classical
  exact if hw : Measurable w then
    ⟨fun x => ν.weighted fun y => w (x, y), ν.measurable_weighted_const hw⟩
  else 0

/-- Nonmeasurable weights give the zero kernel. -/
@[simp]
theorem normalizedSliceKernel_of_not_measurable [SFinite ν] (hw : ¬ Measurable w) :
    normalizedSliceKernel w ν = 0 := by
  rw [normalizedSliceKernel, dite_eq_right hw]

/-- A fibre of the normalized slice kernel is a normalized weighted measure. -/
theorem normalizedSliceKernel_apply [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν x = ν.weighted (fun y => w (x, y)) := by
  rw [normalizedSliceKernel, dite_eq_left hw]
  rfl

/-- Each fibre has density given by its weight divided by the slice mass. -/
theorem normalizedSliceKernel_apply_eq_withDensity [SFinite ν] (hw : Measurable w) (x : α) :
    normalizedSliceKernel w ν x = ν.withDensity (fun y => (w (x, y) : ℝ≥0∞) / Z x) := by
  rw [normalizedSliceKernel_apply hw,
    Measure.weighted_eq_withDensity ν (w := fun y => w (x, y))
      (hw.comp measurable_prodMk_left).aemeasurable]
  simp only [ENNReal.div_eq_inv_mul]

/-- For jointly measurable weights, the normalized slice kernel is the constant reference
kernel weighted by the slice density divided by its mass. -/
theorem normalizedSliceKernel_of_measurable [SFinite ν] (hw : Measurable w) :
    normalizedSliceKernel w ν =
      (Kernel.const α ν).withDensity fun x y => (w (x, y) : ℝ≥0∞) / Z x := by
  ext x : 1
  rw [Kernel.withDensity_apply _ (measurable_div_lintegral_slice hw.coe_nnreal_ennreal),
    Kernel.const_apply, normalizedSliceKernel_apply_eq_withDensity hw]

/-- The normalized slices have uniformly bounded total mass. -/
instance [SFinite ν] : IsFiniteKernel (normalizedSliceKernel w ν) := by
  refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
  by_cases hw : Measurable w
  · rw [normalizedSliceKernel_apply hw]
    exact prob_le_one
  · simp [hw]

/-- Normalizing a measurable nonnegative real slice gives the density divided by its
Bochner integral. The resulting measure is zero on slices of zero or infinite mass. -/
theorem normalizedSliceKernel_apply_ofReal [SFinite ν] {g : α × β → ℝ}
    (hg : Measurable g) (hg₀ : 0 ≤ g) (x : α) :
    normalizedSliceKernel (fun p => (g p).toNNReal) ν x =
      ν.withDensity (fun y => ENNReal.ofReal (g (x, y) / ∫ z, g (x, z) ∂ν)) := by
  let mass := ∫⁻ y, ENNReal.ofReal (g (x, y)) ∂ν
  have hint : ∫ y, g (x, y) ∂ν = mass.toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => hg₀ (x, y))
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
  rw [normalizedSliceKernel_apply hg.real_toNNReal, hint]
  rcases eq_or_ne mass 0 with hz | hz
  · rw [Measure.weighted_eq_zero_of_lintegral_eq_zero hz]
    simp [hz]
  · rw [withDensity_ofReal_div_eq_inv_smul hz, Measure.weighted_def]
    rfl

/-- Composing the first marginal with the normalized slices of a measurable density
recovers the joint measure when the slice mass is finite almost everywhere for the
first reference measure. The first marginal and second reference measure are s-finite.
This adapts Tau Ceti's `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`. -/
theorem compProd_normalizedSliceKernel_eq_withDensity_prod [SFinite ν] [SFinite (m.withDensity Z)]
    (hw : Measurable w) (hfin : ∀ᵐ x ∂m, Z x ≠ ∞) :
    (m.withDensity Z) ⊗ₘ normalizedSliceKernel w ν =
      (m.prod ν).withDensity (fun p => (w p : ℝ≥0∞)) := by
  have hf := hw.coe_nnreal_ennreal
  have hZ : Measurable Z := hf.lintegral_prod_right'
  let d (x : α) (y : β) := (w (x, y) : ℝ≥0∞) / Z x
  have hfst : Measurable (fun p : α × β => Z p.1) := hZ.comp measurable_fst
  have hd : Measurable (Function.uncurry d) := measurable_div_lintegral_slice hf
  have hcancel : (fun p => Z p.1 * d p.1 p.2) =ᵐ[m.prod ν] fun p => (w p : ℝ≥0∞) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hfst.mul hd) hf)).2 ?_
    filter_upwards [hfin] with x htop
    by_cases h0 : Z x = 0
    · have hslice : Measurable (fun y => (w (x, y) : ℝ≥0∞)) := hf.comp measurable_prodMk_left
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
    _ = (m.prod ν).withDensity (fun p => (w p : ℝ≥0∞)) := withDensity_congr_ae hcancel

/-- The normalized slices are probability measures almost everywhere for the first
marginal density exactly when the slice mass is finite almost everywhere for the first
reference measure. -/
theorem ae_isProbabilityMeasure_normalizedSliceKernel_iff [SFinite ν] (hw : Measurable w) :
    (∀ᵐ x ∂m.withDensity Z, IsProbabilityMeasure (normalizedSliceKernel w ν x)) ↔
      ∀ᵐ x ∂m, Z x ≠ ∞ := by
  simp only [normalizedSliceKernel_apply hw, Measure.isProbabilityMeasure_weighted_iff]
  rw [ae_withDensity_iff' hw.coe_nnreal_ennreal.lintegral_prod_right'.aemeasurable]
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
  let w (p : α × β) := (g p).toNNReal
  let W (x : α) := ∫⁻ y, (w (x, y) : ℝ≥0∞) ∂ν
  have hw : Measurable w := hf.measurable_mk.ennreal_toNNReal
  have hfg := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hgw : ∀ᵐ x ∂m, ∀ᵐ y ∂ν, g (x, y) = (w (x, y) : ℝ≥0∞) := by
    filter_upwards [hfg, hfin] with x hx htop
    have hgfin : ∫⁻ y, g (x, y) ∂ν ≠ ∞ := lintegral_congr_ae hx ▸ htop
    exact (coe_toNNReal_ae_eq
      (ae_lt_top' (hf.measurable_mk.comp measurable_prodMk_left).aemeasurable hgfin)).symm
  have hfw : ∀ᵐ x ∂m, ∀ᵐ y ∂ν, f (x, y) = (w (x, y) : ℝ≥0∞) :=
    hfg.mp (hgw.mono fun _ hwx hfx => Filter.EventuallyEq.trans hfx hwx)
  have hZW : Z =ᵐ[m] W := hfw.mono fun _ hx => lintegral_congr_ae hx
  have hm := withDensity_congr_ae hZW
  have : SFinite (m.withDensity W) := hm ▸ inferInstanceAs (SFinite (m.withDensity Z))
  refine ⟨normalizedSliceKernel w ν, inferInstance, ?_, ?_⟩
  · filter_upwards [(withDensity_absolutelyContinuous m Z).ae_le hfw] with x hx
    rw [normalizedSliceKernel_apply_eq_withDensity hw, lintegral_congr_ae hx]
    exact withDensity_congr_ae (hx.mono fun _ hy => congrArg (· / W x) hy.symm)
  · have hWfin : ∀ᵐ x ∂m, W x ≠ ∞ := hfin.mp (hZW.mono fun _ heq hx => heq ▸ hx)
    rw [hm, compProd_normalizedSliceKernel_eq_withDensity_prod hw hWfin]
    have heq : g =ᵐ[m.prod ν] fun p => (w p : ℝ≥0∞) := (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hf.measurable_mk hw.coe_nnreal_ennreal)).2 hgw
    exact withDensity_congr_ae (heq.symm.trans hf.ae_eq_mk.symm)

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
