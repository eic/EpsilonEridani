/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sums and products of coordinate functions against a product of probability measures

Against a finite product `Measure.pi μ` of probability measures, the integral of a sum
`∑ i, f i (x i)` of functions of the separate coordinates is the sum `∑ i, ∫ f i d(μ i)` of
their integrals (`MeasureTheory.integral_fintype_sum_eq_sum`). This is the additive companion of
`MeasureTheory.integral_fintype_prod_eq_prod`; unlike it, it needs the factors to be probability
measures, since each summand is constant in all but one coordinate.

A product `∏ i, f i (x i)` of square-integrable functions of the separate coordinates is
square-integrable against a finite product of σ-finite measures
(`MeasureTheory.memLp_two_pi_prod`), the `L²` companion of
`MeasureTheory.Integrable.fintype_prod_dep`.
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

end Probability

section SigmaFinite

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
  {μ : (i : ι) → Measure (X i)} [∀ i, SigmaFinite (μ i)]

/-- Against a finite product of σ-finite measures, a product `∏ i, f i (x i)` of
square-integrable functions of the separate coordinates is square-integrable. -/
theorem memLp_two_pi_prod {𝕜 : Type*} [NormedField 𝕜] {f : (i : ι) → X i → 𝕜}
    (hf : ∀ i, MemLp (f i) 2 (μ i)) :
    MemLp (fun x : (i : ι) → X i ↦ ∏ i, f i (x i)) 2 (Measure.pi μ) := by
  have hmeas : AEStronglyMeasurable (fun x : (i : ι) → X i ↦ ∏ i, f i (x i)) (Measure.pi μ) :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
      (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ i)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  simp_rw [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod_dep fun i ↦
    (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).1 (hf i)

end SigmaFinite

end MeasureTheory
