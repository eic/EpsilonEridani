/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Proper subspaces are null, without a norm

Mathlib's `MeasureTheory.Measure.addHaar_submodule` states that a proper subspace of a
finite-dimensional normed space is a null set. Here the same is shown for a finite-dimensional
Hausdorff topological vector space, with no norm chosen. Consequently a nonzero linear map is
nonzero almost everywhere.

## Main statements

* `MeasureTheory.Measure.addHaar_submodule_of_finiteDimensional`: a proper subspace is null.
* `LinearMap.ae_apply_ne_zero`: a nonzero linear map vanishes only on a null set.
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
