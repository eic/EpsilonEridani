/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Averages of translates in `Lᵖ`

Let `E` be a second countable topological additive group with a right-invariant measure, such as a
finite-dimensional real normed space with a Haar measure. For a finite measure `μ` on `E` and
`f ∈ Lᵖ(E; F)` with `1 ≤ p < ∞`, the average `∫ y, f (· - y) ∂μ` of the translates of `f` is a
Bochner integral in `Lᵖ`. It is represented by the pointwise integrals `x ↦ ∫ y, f (x - y) ∂μ`, so
it is the convolution of `f` with `μ` (`MeasureTheory.Lp.coeFn_integral_translateLp`). The measure
`μ` may have atoms or be singular.

The statement and proof are adapted from TauCeti's
`MeasureTheory.ComplexMeasure.coeFn_convolutionLp_toLp` and
`MeasureTheory.ComplexMeasure.integrable_translateLp`, in
`TauCeti.MeasureTheory.Function.Lp.Convolution.ComplexMeasure`, which treat complex measures.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- The average of the translates `f (· - y)` of `f ∈ Lᵖ` over a finite measure `μ` is represented
by the pointwise integrals `x ↦ ∫ y, f (x - y) ∂μ`: it is the convolution of `f` with `μ`. -/
theorem coeFn_integral_translateLp {E F : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ν : Measure E}
    [ν.IsAddRightInvariant] [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : Measure E) [IsFiniteMeasure μ] (f : Lp F p ν) :
    ⇑(∫ y, ν.translateLp p (-y) f ∂μ) =ᵐ[ν] fun x ↦ ∫ y, f (x - y) ∂μ := by
  have hint : Integrable (fun y ↦ ν.translateLp p (-y) f) μ := by
    simpa only [one_smul] using
      TauCeti.integrable_smul_translateLp hp (integrable_const (μ := μ) (1 : ℝ)) f
  refine hint.coeFn_integral_Lp (X := fun y x ↦ f (x - y)) ?_ (.of_forall fun y ↦ ?_)
  · exact (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_sub_of_right_invariant ν μ).comp
        Measure.measurePreserving_swap.quasiMeasurePreserving)
  · simpa only [Function.comp_def, sub_eq_add_neg] using Measure.coeFn_translateLp (-y) f

end MeasureTheory.Lp
