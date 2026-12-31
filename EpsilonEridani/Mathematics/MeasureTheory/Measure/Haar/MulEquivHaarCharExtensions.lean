/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Involutions preserve Haar measure

A continuous automorphism of a locally compact group scales Haar measure by a positive factor. For
an involution the square of the factor is one, so the factor is one. In particular a linear
involution of a finite-dimensional real vector space, such as a reflection, preserves every
additive Haar measure.
-/

public section

open MeasureTheory

/-- An involutive continuous automorphism preserves Haar measure. -/
@[to_additive /-- An involutive continuous automorphism preserves additive Haar measure. -/]
theorem ContinuousMulEquiv.measurePreserving_of_involutive {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (e : G ≃ₜ* G)
    (he : Function.Involutive e) : MeasurePreserving e μ μ := by
  have h : mulEquivHaarChar e * mulEquivHaarChar e = 1 := by
    rw [← mulEquivHaarChar_trans, ← mulEquivHaarChar_refl (G := G)]
    congr 1
    ext x
    exact he x
  have h1 : mulEquivHaarChar e = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [sq, h])
  refine ⟨e.continuous.measurable, ?_⟩
  simpa [h1] using mulEquivHaarChar_smul_map μ e

/-- A linear involution of a finite-dimensional real vector space preserves every additive Haar
measure. -/
theorem LinearMap.measurePreserving_of_involutive {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E →ₗ[ℝ] E) (hf : Function.Involutive f) :
    MeasurePreserving f μ μ := by
  have : LocallyCompactSpace E := .of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  exact ContinuousAddEquiv.measurePreserving_of_involutive μ
    (LinearEquiv.ofInvolutive f hf).toContinuousLinearEquiv.toContinuousAddEquiv hf
