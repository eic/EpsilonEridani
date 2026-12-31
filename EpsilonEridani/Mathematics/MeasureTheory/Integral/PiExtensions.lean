/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions

/-!
# Sums and products of coordinate functions against a product of probability measures

Against a finite product `Measure.pi μ` of probability measures, the integral of a sum
`∑ i, f i (x i)` of functions of the separate coordinates is the sum `∑ i, ∫ f i d(μ i)` of
their integrals (`MeasureTheory.integral_fintype_sum_eq_sum`). This is the additive companion of
`MeasureTheory.integral_fintype_prod_eq_prod`; unlike it, it needs the factors to be probability
measures, since each summand is constant in all but one coordinate.

The integral of the complement `1 - ∏ i, (1 - a i (x i))` of a product of complements is
`1 - ∏ i, (1 - ∫ a i d(μ i))` (`MeasureTheory.integral_one_sub_prod_one_sub`).
-/

public section

namespace MeasureTheory

section Probability

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
  {μ : (i : ι) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Against a finite product of probability measures, the integral of a sum `∑ i, f i (x i)` of
integrable functions of the separate coordinates is the sum of their integrals. -/
theorem integral_fintype_sum_eq_sum {f : (i : ι) → X i → E} (hf : ∀ i, Integrable (f i) (μ i)) :
    ∫ x : (i : ι) → X i, ∑ i, f i (x i) ∂(Measure.pi μ) = ∑ i, ∫ x, f i x ∂(μ i) := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_comp_eval (hf i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_comp_eval (hf i).aestronglyMeasurable

/-- Against a finite product of probability measures, the integral of `1 - ∏ i, (1 - a i (x i))` for
integrable functions `a i` of the separate coordinates is the same expression in their integrals. -/
theorem integral_one_sub_prod_one_sub {𝕜 : Type*} [RCLike 𝕜] {a : (i : ι) → X i → 𝕜}
    (ha : ∀ i, Integrable (a i) (μ i)) :
    ∫ x : (i : ι) → X i, (1 - ∏ i, (1 - a i (x i))) ∂(Measure.pi μ) =
      1 - ∏ i, (1 - ∫ x, a i x ∂(μ i)) := by
  rw [integral_const_sub_of_isProbabilityMeasure 1
      (Integrable.fintype_prod_dep (f := fun i x ↦ 1 - a i x) fun i ↦
        (integrable_const 1).sub (ha i)),
    integral_fintype_prod_eq_prod fun i x ↦ 1 - a i x]
  simp only [integral_const_sub_of_isProbabilityMeasure 1 (ha _)]

end Probability

end MeasureTheory
