/-
Copyright (c) 2026 The EpsilonEridani contributors and witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors, witeg4
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Prod.BasicExtensions

/-!
# Null sets for Lebesgue and Haar measures

Mathlib's `MeasureTheory.Measure.addHaar_submodule` states that a proper subspace of a
finite-dimensional normed space is a null set. Here the same is shown for a finite-dimensional
Hausdorff topological vector space, with no norm chosen. Consequently a nonzero linear map is
nonzero almost everywhere. We also show how fiberwise division by nonzero factors affects
null sets and almost-everywhere equalities on products with Lebesgue measure.

## Main statements

* `MeasureTheory.Measure.addHaar_submodule_of_finiteDimensional`: a proper subspace is null.
* `LinearMap.ae_apply_ne_zero`: a nonzero linear map vanishes only on a null set.
* `AEMeasurable.quasiMeasurePreserving_div_prod`: for an s-finite measure `μ`, division of the real
  coordinate by a `μ`-almost everywhere measurable and nonzero factor pulls back null sets of
  `volume.prod μ` to null sets.
* `Filter.EventuallyEq.ae_ae_eq_comp_div_prod` and
  `Filter.EventuallyEq.ae_ae_eq_inv_mul_comp_div_prod`: under the same hypotheses,
  dividing the real coordinate preserves product-almost everywhere equality, including
  when both sides are weighted by the inverse factor.
-/

public section

open MeasureTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A proper subspace of a finite-dimensional real topological vector space is a null set for every
additive Haar measure. -/
theorem MeasureTheory.Measure.addHaar_submodule_of_finiteDimensional (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Submodule ℝ E} (hs : s ≠ ⊤) : μ s = 0 := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hs' : s.comap e.symm.toLinearEquiv.toLinearMap ≠ ⊤ := by
    refine fun h => hs (Submodule.eq_top_iff'.2 fun x => ?_)
    simpa using Submodule.eq_top_iff'.1 h (e x)
  have h := Measure.addHaar_submodule (μ.map e) _ hs'
  rw [Measure.map_apply e.continuous.measurable
    (Submodule.isClosed_of_finiteDimensional _).measurableSet] at h
  convert h using 2
  ext x
  simp

/-- A nonzero linear map on a finite-dimensional real vector space is nonzero almost everywhere, for
every additive Haar measure. -/
theorem LinearMap.ae_apply_ne_zero {F : Type*} [AddCommGroup F] [Module ℝ F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E →ₗ[ℝ] F} (hf : f ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have h := Measure.addHaar_submodule_of_finiteDimensional μ (mt LinearMap.ker_eq_top.1 hf)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  simpa using hx

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For an s-finite measure `μ`, dividing the real coordinate by an almost everywhere measurable
and nonzero factor depending on the second coordinate pulls back null sets of `volume.prod μ`
to null sets. -/
theorem AEMeasurable.quasiMeasurePreserving_div_prod [SFinite μ] {c : α → ℝ}
    (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × α => (p.1 / c p.2, p.2)) (volume.prod μ)
      (volume.prod μ) := by
  refine (measurable_fst.aemeasurable.div (hc.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd)).quasiMeasurePreserving_prodMk_snd_of_left
      (f := fun p : ℝ × α => p.1 / c p.2) ?_
  filter_upwards [hc0] with a ha
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)

/-- If `μ` is s-finite and `c` is `μ`-almost everywhere measurable and nonzero, functions equal
almost everywhere for `volume.prod μ` agree after division of the real coordinate by `c a`, for
Lebesgue-almost every real coordinate and `μ`-almost every `a`. -/
theorem Filter.EventuallyEq.ae_ae_eq_comp_div_prod [SFinite μ] {β : Type*} {c : α → ℝ}
    {f g : ℝ × α → β} (h : f =ᵐ[volume.prod μ] g) (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    ∀ᵐ x : ℝ, (fun a => f (x / c a, a)) =ᵐ[μ] fun a => g (x / c a, a) :=
  Measure.ae_ae_of_ae_prod ((hc.quasiMeasurePreserving_div_prod hc0).ae_eq_comp h)

/-- Under the hypotheses of `ae_ae_eq_comp_div_prod`, the section equality also holds
after weighting both functions by the inverse of the divisor. -/
theorem Filter.EventuallyEq.ae_ae_eq_inv_mul_comp_div_prod [SFinite μ] {c : α → ℝ}
    {f g : ℝ × α → ℝ} (h : f =ᵐ[volume.prod μ] g) (hc : AEMeasurable c μ)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) :
    ∀ᵐ x : ℝ, (fun a => (c a)⁻¹ * f (x / c a, a)) =ᵐ[μ] fun a => (c a)⁻¹ * g (x / c a, a) := by
  filter_upwards [h.ae_ae_eq_comp_div_prod hc hc0] with x hx
  exact hx.mono fun a ha => congrArg ((c a)⁻¹ * ·) ha
