/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The zero set of a linear functional is null

Mathlib's `MeasureTheory.Measure.addHaar_submodule` states that a proper subspace of a
finite-dimensional normed space is a null set. Here the zero set of a nonzero linear functional is
null on a finite-dimensional topological vector space, with no norm chosen.
-/

public section

open MeasureTheory

/-- A nonzero linear functional on a finite-dimensional real vector space is nonzero almost
everywhere, for every additive Haar measure. -/
theorem LinearMap.ae_apply_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hs : LinearMap.ker (f ∘ₗ e.symm.toLinearEquiv.toLinearMap) ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h
    apply hf
    ext x
    simpa using LinearMap.congr_fun h (e x)
  have h := Measure.addHaar_submodule (μ.map e) _ hs
  rw [Measure.map_apply e.continuous.measurable
    (Submodule.isClosed_of_finiteDimensional _).measurableSet] at h
  rw [ae_iff]
  convert h using 2
  ext x
  simp
