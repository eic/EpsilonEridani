/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Set integrals over a subset of a product, slice by slice

For a measurable set `S ⊆ α × β` and an integrand `g` integrable on `S`, Fubini's theorem
integrates `g` over `S` slice by slice: at each `x` the inner integral runs over the vertical slice
`Prod.mk x ⁻¹' S = {y | (x, y) ∈ S}`,

`∫_S g = ∫ dx ∫_{y : (x, y) ∈ S} dy g(x, y)`.

Mathlib states Fubini for the whole product (`MeasureTheory.integral_prod`) and for rectangles
(`MeasureTheory.setIntegral_prod`); this file gives the form for an arbitrary measurable set,
together with the integrability of the outer integrand. A concrete region then only has to compute
its slices. It also gives the invariance of set integrals and integrability over an arbitrary
subset under exchanging the two factors, which Mathlib states only for rectangles
(`MeasureTheory.setIntegral_prod_swap`).

## Main statements

* `EpsilonEridani.setIntegral_prod_eq_integral_setIntegral_mk_preimage`: Fubini over a measurable
  subset of a product, slice by slice.
* `EpsilonEridani.integrable_setIntegral_mk_preimage`: the outer integrand of that formula is
  integrable.
* `EpsilonEridani.setIntegral_preimage_swap`, `EpsilonEridani.integrableOn_preimage_swap_iff`:
  set integrals and integrability over a subset of a product are invariant under exchanging the
  factors.
* `EpsilonEridani.setLIntegral_setLIntegral_eq_lintegral_lintegral_indicator`: an iterated lower
  integral over `x ∈ A` and then `y ∈ B x` is the iterated lower integral over the whole space of
  the extension by zero off the region `{(x, y) | x ∈ A, y ∈ B x}`.
* `EpsilonEridani.setLIntegral_Iic_setLIntegral_inter_Iic_swap`: the two orders of iterated lower
  integration over a triangle `{(u, t) | t ∈ s, t ≤ u ≤ T}` of the square of a linear order
  agree.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory Set

open scoped ENNReal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (α × β)}
  {g : α × β → E}

/-- The integral of the extension by zero of `g` along the vertical line through `x` is the
integral of `g` over the slice of `S` at `x`. -/
theorem integral_indicator_comp_mk (hS : MeasurableSet S) (g : α × β → E) (x : α) :
    ∫ y, S.indicator g (x, y) ∂ν = ∫ y in Prod.mk x ⁻¹' S, g (x, y) ∂ν := by
  rw [← integral_indicator (measurable_prodMk_left hS)]
  simp_rw [← indicator_comp_right (Prod.mk x) (g := g), Function.comp_def]

/-- **Fubini over a measurable subset of a product**: the integral of `g` over `S` is the integral
over `x` of the integral of `g (x, ·)` over the slice `{y | (x, y) ∈ S}`. -/
theorem setIntegral_prod_eq_integral_setIntegral_mk_preimage [SFinite μ] [SFinite ν]
    (hS : MeasurableSet S) (hg : IntegrableOn g S (μ.prod ν)) :
    ∫ p in S, g p ∂μ.prod ν = ∫ x, ∫ y in Prod.mk x ⁻¹' S, g (x, y) ∂ν ∂μ := by
  rw [← integral_indicator hS, integral_prod _ (hg.integrable_indicator hS)]
  simp only [integral_indicator_comp_mk hS]

/-- The outer integrand `x ↦ ∫_{y : (x, y) ∈ S} g(x, y)` of
`setIntegral_prod_eq_integral_setIntegral_mk_preimage` is integrable. -/
theorem integrable_setIntegral_mk_preimage [SFinite ν] (hS : MeasurableSet S)
    (hg : IntegrableOn g S (μ.prod ν)) :
    Integrable (fun x => ∫ y in Prod.mk x ⁻¹' S, g (x, y) ∂ν) μ :=
  (hg.integrable_indicator hS).integral_prod_left.congr
    (Filter.Eventually.of_forall fun x => integral_indicator_comp_mk hS g x)

/-- Set integrals over a subset of a product are invariant under exchanging the factors: the
integral of `g ∘ Prod.swap` over the preimage of `S` under `Prod.swap` is the integral of `g` over
`S`. This generalizes `MeasureTheory.setIntegral_prod_swap` from rectangles to arbitrary sets. -/
theorem setIntegral_preimage_swap [SFinite μ] [SFinite ν] (S : Set (β × α)) (g : β × α → E) :
    ∫ p in Prod.swap ⁻¹' S, g p.swap ∂μ.prod ν = ∫ p in S, g p ∂ν.prod μ :=
  Measure.measurePreserving_swap.setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding g S

omit [NormedSpace ℝ E] in
/-- Integrability over a subset of a product is invariant under exchanging the factors. -/
theorem integrableOn_preimage_swap_iff [SFinite μ] [SFinite ν] {S : Set (β × α)}
    {g : β × α → E} :
    IntegrableOn (fun p => g p.swap) (Prod.swap ⁻¹' S) (μ.prod ν) ↔ IntegrableOn g S (ν.prod μ) :=
  Measure.measurePreserving_swap.integrableOn_comp_preimage
    MeasurableEquiv.prodComm.measurableEmbedding

/-- An iterated lower integral over `x ∈ A` and then `y ∈ B x` is the iterated lower integral
over the whole space of the extension by zero off the region `{(x, y) | x ∈ A, y ∈ B x}`. -/
theorem setLIntegral_setLIntegral_eq_lintegral_lintegral_indicator {A : Set α}
    {B : α → Set β} (hA : MeasurableSet A) (hB : ∀ x, MeasurableSet (B x))
    (f : α → β → ℝ≥0∞) :
    ∫⁻ x in A, ∫⁻ y in B x, f x y ∂ν ∂μ =
      ∫⁻ x, ∫⁻ y, {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1}.indicator (Function.uncurry f) (x, y)
        ∂ν ∂μ := by
  set R := {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1}
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, ← lintegral_indicator (hB x)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B x
    · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ R from ⟨hx, hy⟩),
        Function.uncurry_apply_pair]
    · rw [indicator_of_notMem hy, indicator_of_notMem (s := R) fun h => hy h.2]
  · rw [indicator_of_notMem hx]
    exact ((lintegral_congr fun y => indicator_of_notMem (s := R) (fun h => hx h.1) _).trans
      lintegral_zero).symm

/-- **Tonelli on a triangle.** For a measurable `F ≥ 0` of two variables in a linear order,
integrating `F u t` first over `t ∈ s` with `t ≤ u` and then over `u ≤ T` gives the same as
integrating first over `u ∈ [t, T]` and then over `t ∈ s` with `t ≤ T`: both are the integral over
the triangle `{(u, t) | t ∈ s, t ≤ u ≤ T}`. -/
theorem setLIntegral_Iic_setLIntegral_inter_Iic_swap [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [OpensMeasurableSpace α]
    {μ ν : Measure α} [SFinite μ] [SFinite ν] {F : α → α → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {s : Set α} (hs : MeasurableSet s) (T : α) :
    ∫⁻ u in Iic T, ∫⁻ t in s ∩ Iic u, F u t ∂ν ∂μ =
      ∫⁻ t in s ∩ Iic T, ∫⁻ u in Icc t T, F u t ∂μ ∂ν := by
  let R : Set (α × α) := {p | p.1 ∈ Iic T ∧ p.2 ∈ s ∩ Iic p.1}
  have hR : MeasurableSet R := (measurableSet_le measurable_fst measurable_const).inter
    ((measurable_snd hs).inter (measurableSet_le measurable_snd measurable_fst))
  -- Both sides are the iterated integral of the extension of `F` by zero off the triangle `R`.
  rw [setLIntegral_setLIntegral_eq_lintegral_lintegral_indicator measurableSet_Iic
      (fun u => hs.inter measurableSet_Iic),
    setLIntegral_setLIntegral_eq_lintegral_lintegral_indicator (hs.inter measurableSet_Iic)
      (fun t => measurableSet_Icc),
    lintegral_lintegral_swap (f := fun u t => R.indicator (Function.uncurry F) (u, t))
      (hF.indicator hR).aemeasurable]
  refine lintegral_congr fun t => lintegral_congr fun u => ?_
  have hmem : (u, t) ∈ R ↔ (t, u) ∈ {p : α × α | p.1 ∈ s ∩ Iic T ∧ p.2 ∈ Icc p.1 T} :=
    ⟨fun ⟨huT, hts, htu⟩ => ⟨⟨hts, htu.trans huT⟩, htu, huT⟩,
      fun ⟨⟨hts, _⟩, htu, huT⟩ => ⟨huT, hts, htu⟩⟩
  by_cases h : (u, t) ∈ R
  · rw [indicator_of_mem h, indicator_of_mem (hmem.1 h)]
    simp only [Function.uncurry_apply_pair]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]

end EpsilonEridani
